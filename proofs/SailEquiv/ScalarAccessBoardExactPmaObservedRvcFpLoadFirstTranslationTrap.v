(** * Classify an observed compressed FP load whose first translation fragment faults *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PCBridge ClockBridge
  SailIrqUpdate IrqEquivTimerProfile IrqEquivUpdateFull ScalarAccessUpdateMip SailBoardInputs
  ScalarAccessSampledNoIrq ScalarAccessPointerMask ScalarAccessDirectTranslationCache
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaBoundary ScalarAccessBoardControls
  ScalarAccessBoardTranslationProfile ScalarAccessFpLoadExecution ScalarAccessFpLoadInversion
  ScalarAccessMacroObservation BoundaryOutcomeAgreement SeqMacroOutcome SailMacroOutcome RamChunks
  ScalarAccessBoardCachePostlude ScalarAccessBoardExactPmaFetchTotal ScalarAccessSourceRamTrace
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule ScalarAccessBoardSoftwareMip
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaObservedRamTrapFinish
  ScalarAccessOrdinaryTrapHandler ScalarAccessBoardSourceTranslationFault
  ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect ScalarAccessSampledActiveInversion SailRunDeterminism
  ScalarAccessBoardExactPmaObservedFpAlignedStoreTranslationTrap ScalarAccessFetchDataFrame
  ScalarAccessActiveRvcInversion JumpAlignment ScalarAccessBoardExactPmaFpLoadFirstTranslationFault.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_observed_rvc_fp_load_first_translation_trap `{FloatOps}
    sys h s step_no half fmt rs rd (imm : bv 12) compressed tlb1 ic1 fetch_txns fetched t_fetch walk exc
    waiting final final_mem trace cause target :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let w := scalar_fp_access_width fmt in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let s_irq := sail_mip_before_callback s in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  let postfetch := set_icache (set_tlb h tlb1) ic1 in
  decode16 half = Some (I_FLoad fmt rd rs (sext64 imm)) ->
  sail_misa_c_enabled fetched ->
  (exists tr, sail_run (with_registers reject_effects)
    (Sail.ext_decode_compressed half) fetched compressed fetched tr) ->
  Sail.execute compressed = ST.returnM (ST.ExecuteAs (scalar_sail_fp_load fmt imm rs rd)) ->
  fp_enabled cs = true ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state s_irq)
    rom ram fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1) (ST.F_RVC half) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  (scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] \/
    (translation_active cs eff = true /\ exists first, 0 < first < width_bytes_Z w /\
      @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
        ST.returnM (first, width_bytes_Z w - first))) ->
  translate_addr_direct cfg cs tlb1 priv AccLoad va walk (TransFault exc) ->
  bus_txns_step bus walk ram ram ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (forall fault, cause = exception_code fault ->
    let delegated := (negb (bool_decide (priv = PrivM)) &&
      bv_bit (csr_medeleg cs) (Z.to_N (exception_code fault)))%bool in
    let vec := if delegated then csr_stvec cs else csr_mtvec cs in
    (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
    (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1)) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false cause target) ->
  exists trapped,
    let sys_final := scalar_source_board_tick (scalar_source_board trapped sys ram) in
    cause = exception_code exc /\ target = va /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false cause target) (fetch_txns ++ walk)) trapped ram /\
    waiting = false /\ final_mem = mem /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final trapped final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final trapped final /\
    scalar_board_controls_preserved s final /\ hart_icache trapped = ic1.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff w va s_irq entry postfetch
    Hsource_decode Hc Hdecode Hlower Hfp Hboundary Hwait Hnone Hmatched Hpaging Hsatp Hstatus Hlegal Hpmm Hgeometry
    Hsource Hwalk Hepc Hsd Htrap Hrun Hobserved.
  pose proof Hboundary as Hboundary_initial.
  destruct Hboundary as [Hsingle Hhart0 Hempty Hrel Hdev Hinitial_cache Hcontrols
    Hsoftware Hwaiting Hreservation Hzero Hmisa Hinitial_hartid].
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true).
  { rewrite (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary_initial). reflexivity. }
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (t_update & Hupdate & Hirq_rel & Hmip & Hmask).
  destruct Hmatched as (Hsource_fetch & Hfetch_bus & _ & Hsail_fetch & Hfetched & Hcache & Hfetch_frame).
  assert (Hentry_cache : R_scalar_direct_translation_cache tlb1 entry).
  { apply (scalar_direct_cache_lookup_frame tlb1 fetched); [|exact Hcache].
    unfold entry, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  destruct (scalar_exact_board_postfetch_ram_trap_frame_at 2 sys h s fetched tlb1 ic1
    Hboundary_initial Hfetch_frame
    (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask))
    as (Hmhartid & Hdevices & Hbody_software & Hentry_frame & Hreserve & HS_body).
  assert (Hentry_controls : scalar_exact_board_sv39_controls 0x80000000 entry).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hentry_frame.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto. }
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq))
    (MachineWord.N_to_word 1 1) = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hnone) as (t_irq & Hirq).
  assert (Hreenter : sail_run handle
    (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg (sample_retirement_state s_irq)))
    (sample_retirement_state s_irq, mem) false (sample_retirement_state s_irq, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (scalar_fetch_data_hart_frame_at 2 h s_irq fetched entry tlb1 ic1 Hirq_rel Hfetch_frame
    (fun r _ => eq_refl)) as (_ & Hlanding & Hpostfetch & _ & _).
  assert (Hfetched_misa : ST.register_lookup SailPostlude.sail_misa_reg fetched =
    ST.register_lookup SailPostlude.sail_misa_reg s).
  { rewrite Hfetch_frame by discriminate. rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_frame Hpmm) as Hentry_pmm.
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hirq_active.
  set (sampled := sample_retirement_state s_irq).
  assert (Hsample_active : ST.register_lookup SailPostlude.sail_hart_state_reg sampled = ST.HART_ACTIVE tt).
  { unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (sail_macro_sampled_active_inversion board step_no false (fun _ => true)
    s mem s_irq waiting final final_mem trace t_update Hupdate Hsample_active Hrun)
    as (observed & executed & t_active & Hactive).
  set (instruction := scalar_sail_fp_load fmt imm rs rd).
  destruct (sail_run_hart_active_matched_rvc_redirect_execution_inversion board step_no
    sampled mem fetched half compressed instruction false t_irq [] t_fetch
    observed executed t_active Hc Hdecode Hlower Hirq Hreenter Hsail_fetch Hlanding Hactive)
    as (outcome & t_exec & Hexec & Hexit).
  assert (HS_entry : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa entry))
    (MachineWord.N_to_word 1 1) = true).
  { change (@eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry))
      (MachineWord.N_to_word 1 1) = true).
    unfold entry, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
    rewrite Hfetched_misa. exact HS. }
  destruct (scalar_exact_board_fp_load_first_translation_fault postfetch entry rom ram rs fmt imm exc walk
    Hpostfetch Hentry_cache Hpaging Hsatp Hstatus HS_entry Hlegal Hentry_controls Hentry_pmm
    Hsource Hwalk Hgeometry) as (exception & t_read & Hkind & Hload & Hvirtual).
  destruct (scalar_sail_fp_load_run_inversion handle fmt imm rs rd
    (entry, mem) outcome executed t_exec Hexec)
    as (accessed & result & read_trace & Hread & Hexec_result).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hread Hvirtual) as (-> & -> & _).
  destruct Hexec_result as (Houtcome & Hexecuted & _).
  destruct (scalar_split_load_reported_trap
    (ST.register_lookup sail_priv_reg entry) (scalar_address_exception_context exception va)
    (sail_pc entry) va) as (reported & Hreported & Hreported_label).
  change (outcome = Sail.with_excinst_offset
    (ST.Trap (ST.register_lookup sail_priv_reg entry, scalar_address_exception_context exception va,
      sail_pc entry)) (ST.Virtaddr va)) in Houtcome.
  pose proof (eq_trans Houtcome Hreported) as Htrap_result.
  rewrite Htrap_result in Hexit. subst observed executed.
  assert (Hfault : sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (sail_exception_outcome reported)).
  { eapply sail_scalar_macro_observes_active;
      [exact Hupdate|exact Hirq_active|exact Hactive|exact Hrun|reflexivity]. }
  rewrite Hreported_label, (scalar_address_exception_outcome exc exception va Hkind) in Hfault.
  pose proof (sail_macro_hart_outcome_unique _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hobserved Hfault) as Hsame.
  injection Hsame as Hcause Htarget. subst cause target.
  destruct (Htrap exc eq_refl) as [Hmachine Hvec].
  set (trapped := apply_trap postfetch false (exception_code exc) va).
  assert (Htrap_buf : hart_sbuf trapped = []).
  { unfold trapped, apply_trap, take_trap. cbn beta zeta.
    destruct (_ && _)%bool; exact Hempty. }
  assert (Hmacro : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
    (mkHartMacroObservation (HTrap false (exception_code exc) va) (fetch_txns ++ walk)) trapped ram).
  { assert (Hsource_load : load_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h)
      tlb1 va w walk (LoadFault exc va tlb1)) by now rewrite Hempty.
    assert (Hevent_bus : bus_txns_step bus (fetch_txns ++ walk) ram ram)
      by (eapply bus_txns_step_append; eassumption).
    assert (Hdrain : bus_txns_step bus (scalar_drain_txns (hart_sbuf trapped)) ram ram)
      by (rewrite Htrap_buf; constructor).
    assert (Hbuf_frame : set_sbuf trapped [] = trapped).
    { clear - Htrap_buf. destruct trapped; cbn in *; subst; reflexivity. }
    assert (Htraced : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false (exception_code exc) va)
        ((fetch_txns ++ walk) ++ scalar_drain_txns (hart_sbuf trapped))) (set_sbuf trapped []) ram).
    { eapply LabeledMacro with
        (event := HBus (fetch_txns ++ walk)) (h1 := trapped) (b1 := ram).
      - exact Hempty.
      - pose proof Hsource_fetch as Hdecoded_fetch.
        rewrite Hsource_decode in Hdecoded_fetch.
        apply LabeledBoundaryBus.
        eapply StepUsing_FP_LoadFault with (fw := fmt) (frd := rd) (rs1 := rs)
          (imm := sext64 imm) (tlb1 := tlb1) (len := 2) (raw := zext32 half).
        + exact Hwait.
        + exact Hnone.
        + exact Hdecoded_fetch.
        + exact Hfp.
        + exact Hsource_load.
      - exact Hevent_bus.
      - exact Hdrain. }
    now rewrite Hbuf_frame, Htrap_buf, app_nil_r in Htraced. }
  assert (Hsafe : Forall scalar_ram_load_store_success (fetch_txns ++ walk)).
  { apply Forall_app. split.
    - exact (scalar_exact_board_fetch_trace_success h ram fetch_txns _ Hsource_fetch Hfetch_bus).
    - exact (scalar_sail_board_fault_translation_trace_success 0x80000000 0 cs tlb1 priv AccLoad
        va walk exc ram ltac:(lia) Hsource Hwalk). }
  destruct (scalar_exact_board_observed_ram_trap_finish sys h postfetch s s_irq entry step_no exc
    exception va (ST.Virtaddr va) reported _ t_update t_active (fetch_txns ++ walk)
    waiting final final_mem trace Hboundary_initial Hmhartid Hkind Hpostfetch Hwait Hdevices Hbody_software
    Hentry_cache Hentry_frame Hreserve HS_body Hepc Hsd Hmachine Hvec Hupdate
    Hirq_active (eq_sym Hreported) Hactive Hsafe Hmacro Hrun)
    as (Hwaiting' & Hmem' & _ & Hround & Hboundary_final & Hcontrols_final).
  exists trapped. cbn zeta. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Hmacro|]. split; [exact Hwaiting'|]. split; [exact Hmem'|].
  split; [exact Hround|]. split; [exact Hboundary_final|]. split; [exact Hcontrols_final|].
  unfold trapped, apply_trap, take_trap, postfetch. cbn beta zeta. destruct (_ && _)%bool; reflexivity.
Qed.
