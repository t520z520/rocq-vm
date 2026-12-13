(** * Reflect a base floating-point store whose first translation fragment faults *)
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
  ScalarAccessBoardTranslationProfile ScalarAccessFpLoadExecution ScalarAccessFpLoadInversion ScalarAccessFpLoadDecode
  ScalarAccessMacroObservation BoundaryOutcomeAgreement SeqMacroOutcome SailMacroOutcome RamChunks
  ScalarAccessBoardCachePostlude ScalarAccessBoardExactPmaFetchTotal ScalarAccessSourceRamTrace
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule ScalarAccessBoardSoftwareMip
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaObservedRamTrapFinish
  ScalarAccessOrdinaryTrapHandler ScalarAccessBoardSourceTranslationFault
  ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect ScalarAccessSampledActiveInversion SailRunDeterminism
  ScalarAccessBoardExactPmaObservedFpAlignedStoreTranslationTrap ScalarAccessFetchDataFrame
  ScalarAccessActiveBaseInversion ScalarAccessRawFpMemoryEncoding FenceEquiv PrivEquiv_MretSretMacro JumpAlignment ScalarAccessBoardExactPmaFpStoreSingletonTranslationFault
  ScalarAccessBoardExactPmaFpStoreSplitFirstTranslationFault
  ScalarAccessBoardExactPmaFp64VirtualWriteFaultExecute
  ScalarAccessBoardExactPmaFp32VirtualWriteFaultExecute ScalarAccessFpStoreExecution ScalarAccessExecuteStore.

From Stdlib Require Import Relations.Relation_Operators.
From RocqVMProofs.SailEquiv Require Import MacroSchedule ICacheBoundary ScalarAccessGeometry
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessBoardExactPmaKnownSourceFetchMatch
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardMachinePmmFramedChain.

Import ListNotations.
Open Scope Z_scope.

Local Definition raw_fp_board := sail_rva20s64_board_config 0x80000000.
Local Definition raw_fp_cfg := board_to_platform_cfg raw_fp_board 0.
Local Definition raw_fp_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition raw_fp_ram_bus := ram_bus_step (vb_ram_base raw_fp_board) (vb_ram_size raw_fp_board).

Definition scalar_exact_board_source_raw_fp_store_first_translation_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs raw_fp_board sys 0) (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists raw fetch_txns tlb ic fmt exc walk,
    fetch_instr_direct raw_fp_cfg h fetch_txns
      (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step raw_fp_ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    bv_extract 0 7 raw = Z_to_bv 7 0x27 /\
    bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt /\
    let rs := bv_extract 15 5 raw in
    let va := bv_add (read_xreg h rs)
      (sext64 (bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw))) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    translate_addr_direct raw_fp_cfg cs tlb priv AccStore va walk (TransFault exc) /\
    bus_txns_step raw_fp_ram_bus walk (sys_ram sys) (sys_ram sys).

Definition scalar_exact_board_source_raw_fp_store_first_translation_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = raw_fp_memory sys ->
    scalar_exact_board_source_raw_fp_store_first_translation_case sys h.

(** The source store fault and the generated instruction trap. *)
Theorem scalar_exact_board_source_raw_fp_store_first_translation_body
    h entry rom ram (raw : bv 32) fmt exc walk :
  let board := raw_fp_board in
  let cfg := raw_fp_cfg in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let w := scalar_fp_access_width fmt in
  let rs := bv_extract 15 5 raw in
  let src := bv_extract 20 5 raw in
  let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  R_hart h entry ->
  R_scalar_direct_translation_cache (hart_tlb h) entry ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry))
    (MachineWord.N_to_word 1 1) = true ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_sv39_controls 0x80000000 entry ->
  scalar_pmm_disabled entry eff ->
  (scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] \/
    (translation_active cs eff = true /\ exists first, 0 < first < width_bytes_Z w /\
      @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
        ST.returnM (first, width_bytes_Z w - first))) ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransFault exc) ->
  bus_txns_step raw_fp_ram_bus walk ram ram ->
  exists exception,
    scalar_address_exception exc exception /\
    store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w
      (word_to_le_bytes w (read_freg h src)) walk (StoreFault exc va [] (hart_tlb h)) /\
    exists full_trace,
      sail_run (sail_scalar_physical_effects board)
        (Sail.execute (scalar_sail_fp_store fmt imm rs src))
        (entry, mkSailPhysicalMemory rom ram)
        (Sail.with_excinst_offset
          (ST.Trap (ST.register_lookup sail_priv_reg entry,
            scalar_address_exception_context exception va, sail_pc entry)) (ST.Virtaddr va))
        (entry, mkSailPhysicalMemory rom ram) full_trace.
Proof.
  intros board cfg cs priv eff w rs src imm va Hhart Hcache Hpaging Hsatp
    Hstatus HS Hlegal Hcontrols Hpmm Hranges Hfault Hwalk.
  assert (Hfault_run :
    exists exception trace,
    scalar_address_exception exc exception /\
    store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w
      (word_to_le_bytes w (read_freg h src)) walk (StoreFault exc va [] (hart_tlb h)) /\
    sail_run (sail_scalar_physical_effects board)
      (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm)
        (width_bytes_Z w) (scalar_store_payload w (read_freg h src))
        (ST.Store ST.Data) false false false)
      (entry, mkSailPhysicalMemory rom ram) (Values.Err (Sail.with_excinst_offset
        (ST.Trap (ST.register_lookup sail_priv_reg entry,
          scalar_address_exception_context exception va, sail_pc entry)) (ST.Virtaddr va)))
      (entry, mkSailPhysicalMemory rom ram) trace).
  { destruct Hranges as [Hsingle | (Hactive & first & Hfirst & Hsplit)].
    - eapply scalar_exact_board_fp_store_singleton_translation_fault; eassumption.
    - eapply scalar_exact_board_fp_store_split_first_translation_fault; eassumption. }
  destruct Hfault_run as (exception & trace & Hkind & Hstore & Hvirtual).
  exists exception. split; [exact Hkind|]. split; [exact Hstore|].
  destruct fmt.
  - eapply scalar_exact_board_fp32_execute_from_virtual_write_fault; eassumption.
  - eapply scalar_exact_board_fp64_execute_from_virtual_write_fault; eassumption.
Qed.


Theorem scalar_exact_board_source_raw_fp_store_first_translation_trap `{FloatOps}
    sys h s step_no raw fmt tlb1 ic1 fetch_txns fetched t_fetch walk exc
    waiting final final_mem trace :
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
  let eff := effective_priv cs priv AccStore in
  let rs := bv_extract 15 5 raw in
  let src := bv_extract 20 5 raw in
  let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
  let w := scalar_fp_access_width fmt in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let s_irq := sail_mip_before_callback s in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let postfetch := set_icache (set_tlb h tlb1) ic1 in
  bv_extract 0 7 raw = Z_to_bv 7 0x27 ->
  bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt ->
  fp_enabled cs = true ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state s_irq)
    rom ram fetch_txns (FetchOk 4 raw (decode32 raw) tlb1 ic1) (ST.F_Base raw) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  (scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] \/
    (translation_active cs eff = true /\ exists first, 0 < first < width_bytes_Z w /\
      @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
        ST.returnM (first, width_bytes_Z w - first))) ->
  translate_addr_direct cfg cs tlb1 priv AccStore va walk (TransFault exc) ->
  bus_txns_step bus walk ram ram ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (forall fault,
    let delegated := (negb (bool_decide (priv = PrivM)) &&
      bv_bit (csr_medeleg cs) (Z.to_N (exception_code fault)))%bool in
    let vec := if delegated then csr_stvec cs else csr_mtvec cs in
    (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
    (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1)) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  exists trapped,
    let sys_final := scalar_source_board_tick (scalar_source_board trapped sys ram) in
    sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
      (HTrap false (exception_code exc) va) /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false (exception_code exc) va) (fetch_txns ++ walk)) trapped ram /\
    waiting = false /\ final_mem = mem /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final trapped final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final trapped final /\
    scalar_board_controls_preserved s final /\ hart_icache trapped = ic1.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff rs src imm w va s_irq entry postfetch
    Hopcode Hwidth Hfp Hboundary Hwait Hnone Hmatched Hpaging Hsatp Hstatus Hlegal Hpmm Hgeometry
    Hsource Hwalk Hepc Hsd Htrap Hrun.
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
  destruct (scalar_exact_board_postfetch_ram_trap_frame_at 4 sys h s fetched tlb1 ic1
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
  destruct (scalar_fetch_data_hart_frame_at 4 h s_irq fetched entry tlb1 ic1 Hirq_rel Hfetch_frame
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
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary_initial) as Hmisa_reg.
  assert (HF :
    @eq_vec 1 (Sail._get_Misa_F (ST.register_lookup SailPostlude.sail_misa_reg fetched)) ('b"1") = true).
  { rewrite Hfetched_misa.
    change (@eq_vec 1 (Sail._get_Misa_F (ST.register_lookup sail_r_misa s)) ('b"1") = true).
    rewrite Hmisa_reg. reflexivity. }
  assert (HD :
    @eq_vec 1 (Sail._get_Misa_D (ST.register_lookup SailPostlude.sail_misa_reg fetched)) ('b"1") = true).
  { rewrite Hfetched_misa.
    change (@eq_vec 1 (Sail._get_Misa_D (ST.register_lookup sail_r_misa s)) ('b"1") = true).
    rewrite Hmisa_reg. reflexivity. }
  pose proof (R_hart_frame_tlb _ _ _ (R_hart_sample_retirement h s_irq Hirq_rel) Hfetch_frame)
    as Hfetched_hart.
  destruct (scalar_sail_decode_fp_store_on_board board mem h fetched raw fmt Hfetched_hart
    Hfp HF (fun _ => HD) Hopcode Hwidth) as (t_decode & Hdecode).
  set (instruction := scalar_sail_fp_store fmt imm rs src).
  destruct (sail_run_hart_active_matched_base_execution_inversion board step_no
    sampled mem fetched mem fetched mem raw instruction false t_irq [] t_fetch t_decode
    observed executed t_active Hirq Hreenter Hsail_fetch Hdecode Hlanding Hactive)
    as (executed_body & outcome & t_exec & Hexec & Hexit).
  assert (HS_entry : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa entry))
    (MachineWord.N_to_word 1 1) = true).
  { change (@eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry))
      (MachineWord.N_to_word 1 1) = true).
    unfold entry, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
    rewrite Hfetched_misa. exact HS. }
  destruct (scalar_exact_board_source_raw_fp_store_first_translation_body
    postfetch entry rom ram raw fmt exc walk Hpostfetch Hentry_cache
    Hpaging Hsatp Hstatus HS_entry Hlegal Hentry_controls Hentry_pmm Hgeometry Hsource Hwalk)
    as (exception & Hkind & Hstore & t_body & Hbody).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hexec Hbody)
    as (Houtcome & Hexecuted & _).
  destruct (scalar_split_load_reported_trap
    (ST.register_lookup sail_priv_reg entry) (scalar_address_exception_context exception va)
    (sail_pc entry) va) as (reported & Hreported & Hreported_label).
  change (outcome = Sail.with_excinst_offset
    (ST.Trap (ST.register_lookup sail_priv_reg entry, scalar_address_exception_context exception va,
      sail_pc entry)) (ST.Virtaddr va)) in Houtcome.
  pose proof (eq_trans Houtcome Hreported) as Htrap_result.
  rewrite Htrap_result in Hexit. destruct Hexit as [Hobserved Hactive_final].
  subst observed executed executed_body.
  assert (Hfault : sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (sail_exception_outcome reported)).
  { eapply sail_scalar_macro_observes_active;
      [exact Hupdate|exact Hirq_active|exact Hactive|exact Hrun|reflexivity]. }
  rewrite Hreported_label, (scalar_address_exception_outcome exc exception va Hkind) in Hfault.
  destruct (Htrap exc) as [Hmachine Hvec].
  set (trapped := apply_trap postfetch false (exception_code exc) va).
  assert (Htrap_buf : hart_sbuf trapped = []).
  { unfold trapped, apply_trap, take_trap. cbn beta zeta.
    destruct (_ && _)%bool; exact Hempty. }
  assert (Hmacro : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
    (mkHartMacroObservation (HTrap false (exception_code exc) va) (fetch_txns ++ walk)) trapped ram).
  { assert (Hsource_store : store_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h)
      tlb1 va w (word_to_le_bytes w (read_freg h src)) walk (StoreFault exc va [] tlb1))
      by now rewrite Hempty.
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
        rewrite (scalar_decode_raw_fp_store raw fmt Hopcode Hwidth) in Hdecoded_fetch.
        assert (Hpostfetch_buf : set_sbuf postfetch [] = postfetch).
        { unfold postfetch, set_sbuf, set_icache, set_tlb.
          destruct h; cbn in Hempty |- *. subst; reflexivity. }
        unfold trapped. rewrite <- Hpostfetch_buf at 1.
        apply LabeledBoundaryBus.
        eapply StepUsing_FP_StoreFault with (fw := fmt) (frs2 := src) (rs1 := rs)
          (imm := sext64 imm) (tlb1 := tlb1) (len := 4) (raw := raw).
        + exact Hwait.
        + exact Hnone.
        + exact Hdecoded_fetch.
        + exact Hfp.
        + exact Hsource_store.
      - exact Hevent_bus.
      - exact Hdrain. }
    now rewrite Hbuf_frame, Htrap_buf, app_nil_r in Htraced. }
  assert (Hsafe : Forall scalar_ram_load_store_success (fetch_txns ++ walk)).
  { apply Forall_app. split.
    - exact (scalar_exact_board_fetch_trace_success h ram fetch_txns _ Hsource_fetch Hfetch_bus).
    - exact (scalar_sail_board_fault_translation_trace_success 0x80000000 0 cs tlb1 priv AccStore
        va walk exc ram ltac:(lia) Hsource Hwalk). }
  destruct (scalar_exact_board_observed_ram_trap_finish sys h postfetch s s_irq entry step_no exc
    exception va (ST.Virtaddr va) reported _ t_update t_active (fetch_txns ++ walk)
    waiting final final_mem trace Hboundary_initial Hmhartid Hkind Hpostfetch Hwait Hdevices Hbody_software
    Hentry_cache Hentry_frame Hreserve HS_body Hepc Hsd Hmachine Hvec Hupdate
    Hirq_active (eq_sym Hreported) Hactive Hsafe Hmacro Hrun)
    as (Hwaiting' & Hmem' & _ & Hround & Hboundary_final & Hcontrols_final).
  exists trapped. cbn zeta. split; [exact Hfault|].
  split; [exact Hmacro|]. split; [exact Hwaiting'|]. split; [exact Hmem'|].
  split; [exact Hround|]. split; [exact Hboundary_final|]. split; [exact Hcontrols_final|].
  unfold trapped, apply_trap, take_trap, postfetch. cbn beta zeta. destruct (_ && _)%bool; reflexivity.
Qed.

Local Definition handle := sail_scalar_physical_effects raw_fp_board.

Theorem scalar_exact_board_source_raw_fp_store_first_translation_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_fp_store_first_translation_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (raw_fp_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = raw_fp_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (raw_fp_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros [(Hreach & Hcoherent & Hboundary) HpmmM] Hexit Htick
    (Hwait & Hnone & Hfs & raw & fetch_txns & tlb & ic & fmt & exc & walk
      & Hfetch & Hbus & Hopcode & Hwidth & Htranslate & Hwalk) Hrun.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (raw_fp_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Haligned & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s fetch_txns raw tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  assert (Heff : scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccStore)).
  { apply Hpmm. intros _. exact HpmmM. }
  set (va := bv_add (read_xreg h (bv_extract 15 5 raw)) (sext64 (bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)))) in *.
  set (w := scalar_fp_access_width fmt).
  set (paged := translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccStore)).
  assert (Hgeometry :
    scalar_virtual_ranges paged va w = [(va, width_bytes w)] \/
    (paged = true /\ exists first, 0 < first < width_bytes_Z w /\
       @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
         ST.returnM (first, width_bytes_Z w - first))).
  { unfold scalar_virtual_ranges.
    destruct paged; [|now left].
    cbn [andb].
    destruct (4096 - bv_unsigned va `mod` 4096 <? Z.of_nat (width_bytes w)) eqn:Hsplit;
      [|now left].
    apply Z.ltb_lt in Hsplit. right. split; [reflexivity|].
    assert (Hwidth_range : 1 <= width_bytes_Z w <= 8).
    { destruct fmt; cbv [w scalar_fp_access_width width_bytes_Z width_bytes]; lia. }
    exists (scalar_first_page_bytes (bv_unsigned va) (width_bytes_Z w)).
    split.
    - unfold scalar_first_page_bytes, width_bytes_Z.
      rewrite Z.min_r by lia.
      pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)). lia.
    - exact (sail_scalar_page_split va (width_bytes_Z w) Hwidth_range). }
  destruct (@scalar_exact_board_source_raw_fp_store_first_translation_trap SailFloatOps
    sys h s (input_step_no i) raw fmt tlb ic fetch_txns fetched t_fetch walk exc
    waiting final final_mem trace Hopcode Hwidth Hfs Hboundary Hwait Hnone Hmatch
    Hpaging Hsatp Hstatus Hpmp Heff Hgeometry Htranslate Hwalk Hepc Hsd
    (fun fault => conj (fun _ => Hgva) (Hvec (exception_code fault))) Hfixed)
    as (trapped & Hobserved & Hlabel & _ & Hmem & Hclock & Hexact & Hcontrols & Hic).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))) in *.
  exists sys_final, trapped, (mkHartMacroObservation (HTrap false (exception_code exc) va)
    (fetch_txns ++ walk)).
  split; [exact Hmem|].
  destruct Hclock as [[Hsilent _ _] _].
  split.
  - split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM)].
    split.
    + eapply rt_trans; [exact Hreach|].
      exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hsilent).
    + split; [|exact Hexact].
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache trapped)).
      rewrite Hic.
      exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
        (sys_ram sys) fetch_txns 4 raw (decode32 raw) tlb ic (sys_ram sys)
        ltac:(lia) Hcoherent Hfetch Hbus)).
  - split; [split; [left; exact Hlabel|exact Hsilent]|now rewrite Hexit].
Qed.

Theorem scalar_exact_board_source_raw_fp_store_first_translation_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_store_first_translation_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_fp_store_first_translation_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
