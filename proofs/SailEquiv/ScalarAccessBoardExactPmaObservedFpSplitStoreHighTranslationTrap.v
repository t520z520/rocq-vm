(** * Reflect an observed high-fragment FSW or FSD translation trap at the exact board boundary *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv FenceEquiv PCBridge ClockBridge
  SailIrqUpdate IrqEquivTimerProfile ScalarAccessUpdateMip SailBoardInputs
  ScalarAccessSampledNoIrq ScalarAccessPointerMask ScalarAccessDirectTranslationCache
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaFetch
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardControls ScalarAccessBoardTraceRegisterFrame ScalarAccessBoardTranslationProfile
  ScalarAccessBoardExactPmaFpAlignedLoadAgreement ScalarAccessBoardExactPmaFpAlignedLoadBody
  ScalarAccessFpLoadExecution ScalarAccessFpLoadDecode ScalarAccessRawFpMemoryEncoding
  ScalarAccessAlignedLoadFrameMacro ScalarAccessCounterGates ScalarAccessAlignedVirtualLoad
  ScalarAccessBoardExactPmaLoadErrorOrigin PrivEquiv_MretSretMacro ScalarAccessMacroObservation ActiveOpImm RamChunks BoundaryOutcomeAgreement SeqMacroOutcome.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardCachePostlude IrqEquivUpdateFull MemComposition ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardClockProfile ScalarAccessBoardMisaProfile.
From RocqVM.ISA Require Import Decode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaLoadBoardFinish ScalarAccessBoardSoftwareMip
  ScalarAccessBoardExactPmaFetchReplay.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamRetirementFinish
  ScalarAccessFpSignState FloatEquiv_Freg FloatEquiv_Dirty TryStepSuccess
  ScalarAccessBoardBoundary ScalarAccessBoardPostlude XRegBridge LrScEquiv SigEquiv IrqEquivSourceMipBridge ScalarAccessBoardScalarSetup.
Open Scope Z_scope.
Import ListNotations.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedRamTrapFinish
  ScalarAccessSourceFpLoadFault ScalarAccessOrdinaryTrapHandler ScalarAccessBoardSourceTranslationFault.


From RocqVMProofs.SailEquiv Require Import PmpEquiv Sv39EquivWalkBody ScalarAccessPaging ScalarAccessSetupPmm
  ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect ScalarAccessBoardExactPmaFpAlignedLoadFaultFragment
  ScalarAccessBoardExactPmaTwoFragmentRamLoadLowFault ScalarAccessSampledActiveInversion
  SailRunDeterminism ScalarAccessActiveBaseInversion ScalarAccessFpLoadInversion
  ScalarAccessBoardExactPmaLoadSetupInversion ScalarAccessExecuteLoadInversion
  ScalarAccessBoardExactPmaLoadVirtualErrorAddressPhase
  ScalarAccessBoardExactPmaLoadBoardFinishLength ScalarAccessBoardExactPmaLoadTranslationContext ScalarAccessBoardExactPmaTwoFragmentRamLoadFault ScalarAccessBoardExactPmaTranslation ScalarAccessSourceTranslation
  ScalarAccessBoardExactPmaObservedFpAlignedLoadTranslationTrap.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFpSplitStoreHighTranslationFault
  ScalarAccessBoardExactPmaObservedWrittenRamTrapFinish ScalarAccessSourceFpStoreFault IrqEquivActive
  ScalarAccessFpStoreExecution ScalarAccessFpStoreInversion ScalarAccessVirtualEntry ScalarAccessExecuteStore ScalarAccessSetupPmm.

Theorem scalar_exact_board_observed_fp_split_store_high_fault `{FloatOps}
    sys h s step_no raw fmt first walk_low pa_low final_tlb walk_high exc fault_va
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace cause target :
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
  let w := scalar_fp_access_width fmt in
  let rs := bv_extract 15 5 raw in
  let src := bv_extract 20 5 raw in
  let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let low_bytes := firstn (Z.to_nat first) (word_to_le_bytes w (read_freg h src)) in
  let mid_ram := mem_write_bytes ram pa_low low_bytes in
  let mid_mem := mkSailPhysicalMemory rom mid_ram in
  let data_txns := walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes) ++ walk_high in
  bv_extract 0 7 raw = Z_to_bv 7 0x27 ->
  bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt ->
  fp_enabled cs = true ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk 4 raw (decode32 raw) tlb1 ic1) (ST.F_Base raw) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  (forall entry,
    let postfetch := set_icache (set_tlb h tlb1) ic1 in
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb1 entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    exists body exception t_write,
      R_hart (set_tlb postfetch final_tlb) body /\
      R_scalar_direct_translation_cache final_tlb body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      scalar_address_exception exc exception /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb1 va w
        (word_to_le_bytes w (read_freg h src)) data_txns (StoreFault exc fault_va [] final_tlb) /\
      bus_txns_step bus data_txns ram mid_ram /\
      Forall scalar_ram_load_store_success data_txns /\
      sail_run handle
        (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w)
          (scalar_store_payload w (read_freg h src)) (ST.Store ST.Data)
          {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
             ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
          false false false)
        (entry, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context exception fault_va, sail_pc body)))
        (body, mid_mem) t_write) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (forall exc, cause = exception_code exc ->
    let delegated := (negb (bool_decide (priv = PrivM)) &&
      bv_bit (csr_medeleg cs) (Z.to_N (exception_code exc)))%bool in
    let vec := if delegated then csr_stvec cs else csr_mtvec cs in
    (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
    (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1)) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false cause target) ->
  exists trapped,
    let sys_final := scalar_source_board_tick (scalar_source_board trapped sys mid_ram) in
    cause = exception_code exc /\ target = fault_va /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false cause target) (fetch_txns ++ data_txns)) trapped mid_ram /\
    waiting = false /\ final_mem = mid_mem /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final trapped final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final trapped final /\
    scalar_board_controls_preserved s final /\
    hart_icache trapped = ic1.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff w rs src imm va low_bytes mid_ram mid_mem data_txns Hopcode Hwidth Hfp Hboundary
    Hwait Hnone Hmatched Hpaging Hsatp Hstatus Hlegal Hpmm Hprovide Hepc Hsd Htrap Hrun Hobserved.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa_reg.
  pose proof Hboundary as Hboundary_initial.
  destruct Hboundary as [Hsingle Hhart0 Hempty Hrel Hdev Hinitial_cache Hcontrols
    Hsoftware Hwaiting Hreservation Hzero Hmisa Hmhartid].
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true) by (rewrite Hmisa_reg; reflexivity).
  set (s_irq := sail_mip_before_callback s).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (t_update & Hupdate & Hirq_rel & Hmip & Hmask).
  pose proof Hmatched as Hfetch_match.
  destruct Hmatched as (Hsource_fetch & Hfetch_bus & _ & Hsail_fetch
    & Hfetched & Hfetched_cache & Hfetch_frame).
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _ Hsource_fetch Hfetch_bus)
    as Hsafe_fetch.
  rewrite (scalar_decode_raw_fp_store raw fmt Hopcode Hwidth) in Hsource_fetch.
  set (entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  assert (Hentry_cache : R_scalar_direct_translation_cache tlb1 entry).
  { apply (scalar_direct_cache_lookup_frame tlb1 fetched); [|exact Hfetched_cache].
    unfold entry, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  pose proof (scalar_board_controls_through_translation s fetched entry Hfetch_frame
    ltac:(reflexivity)) as Hentry_frame.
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
  destruct (scalar_fetch_data_hart_frame h s_irq fetched entry tlb1 ic1 Hirq_rel Hfetch_frame
    (fun r _ => eq_refl)) as (_ & Hlanding & Hpostfetch & _ & _).
  assert (Hfetched_misa : ST.register_lookup SailPostlude.sail_misa_reg fetched =
    ST.register_lookup SailPostlude.sail_misa_reg s).
  { rewrite Hfetch_frame by discriminate.
    rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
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
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_frame Hpmm) as Hentry_pmm.
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hirq_active.
  set (sampled := sample_retirement_state s_irq).
  assert (Hsample_active :
    ST.register_lookup SailPostlude.sail_hart_state_reg sampled = ST.HART_ACTIVE tt).
  { unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (sail_macro_sampled_active_inversion board step_no false (fun _ => true)
    s mem s_irq waiting final final_mem trace t_update Hupdate Hsample_active Hrun)
    as (observed & executed & t_active & Hactive).
  set (instruction := scalar_sail_fp_store fmt imm rs src).
  destruct (sail_run_hart_active_matched_base_execution_inversion board step_no sampled mem
    fetched mem fetched mem raw instruction false t_irq [] t_fetch t_decode observed executed t_active
    Hirq Hreenter Hsail_fetch Hdecode Hlanding Hactive)
    as (body & outcome & t_exec & Hexec & Hexit).
  set (postfetch := set_icache (set_tlb h tlb1) ic1) in Hpostfetch.
  set (h_data := set_tlb postfetch final_tlb).
  destruct (Hprovide entry Hpostfetch Hentry_cache Hentry_controls)
    as (mid & exception & t_write & Hdata & Hdata_cache & Hdata_frame & Hkind
      & Hstore & Hdata_bus & Hdata_safe & Hcanonical_write).
  assert (HS_entry : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa entry))
    (MachineWord.N_to_word 1 1) = true).
  { change (@eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry)) (MachineWord.N_to_word 1 1) = true).
    unfold entry, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
    rewrite Hfetched_misa. exact HS. }
  destruct (sail_scalar_access_setup_from_pmm_profile board postfetch entry mem true w rs imm
    Hpostfetch Hstatus (scalar_paging_registers_from_hart postfetch entry eff Hpostfetch Hpaging Hsatp) HS_entry Hentry_pmm)
    as (t_info & t_addr & t_paging & Hinfo & Haddress & _).
  set (ctx := scalar_address_exception_context exception fault_va).
  assert (Hno_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs memory]. reflexivity. }
  pose proof (sail_vmem_write_explicit_fault _ Hno_extra _ _ _ _ _ _ _ _ _ _ _ _ Haddress Hcanonical_write)
    as Hexplicit.
  assert (Hvirtual : sail_run handle
    (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
      (scalar_store_payload w (read_freg h src)) (ST.Store ST.Data) false false false)
    (entry, mem) (Values.Err (Sail.with_excinst_offset
      (ST.Trap (ST.register_lookup sail_priv_reg mid, ctx, sail_pc mid)) (ST.Virtaddr va)))
    (mid, mid_mem) (t_info ++ t_addr ++ t_write)).
  { unfold Sail.vmem_write. eapply sail_run_bind; eassumption. }
  destruct (scalar_sail_fp_store_run_inversion handle Hno_extra fmt imm rs src
    (entry, mem) outcome body t_exec Hexec)
    as (value & read_state & result & t_source & t_virtual & Hfread & Hwrite & Hexec_result & _).
  destruct (fp_rF_bits_runs reject_effects entry src) as (t_expected & Hexpected).
  pose proof (R_hart_freg _ _ src Hpostfetch) as Hfreg.
  change (read_freg postfetch src = sail_fread2 entry src) in Hfreg.
  rewrite <- Hfreg in Hexpected.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hexpected) as Hexpected_board.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hfread Hexpected_board)
    as (-> & -> & _).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hwrite Hvirtual)
    as (-> & -> & _).
  destruct (scalar_split_load_reported_trap
    (ST.register_lookup sail_priv_reg mid) ctx (sail_pc mid) va)
    as (reported & Hreported & Hreported_label).
  change (outcome = Sail.with_excinst_offset
    (ST.Trap (ST.register_lookup sail_priv_reg mid, ctx, sail_pc mid)) (ST.Virtaddr va))
    in Hexec_result.
  pose proof (eq_trans Hexec_result Hreported) as Htrap_result.
  rewrite Htrap_result in Hexit. destruct Hexit as [-> ->].
  assert (Hfault : sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (sail_exception_outcome reported)).
  { eapply sail_scalar_macro_observes_active;
      [exact Hupdate|exact Hirq_active|exact Hactive|exact Hrun|reflexivity]. }
  rewrite Hreported_label in Hfault. unfold ctx in Hfault.
  rewrite (scalar_address_exception_outcome exc exception fault_va Hkind) in Hfault.
  pose proof (sail_macro_hart_outcome_unique _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hobserved Hfault)
    as Hsame.
  injection Hsame as Hcause Htarget.
  destruct (Htrap exc Hcause) as [Hmachine Hvec].
  subst cause target.
  set (trapped := apply_trap h_data false (exception_code exc) fault_va).
  assert (Htrap_buf : hart_sbuf trapped = []).
  { unfold trapped, apply_trap, take_trap, h_data, postfetch. cbn beta zeta.
    destruct (_ && _)%bool; exact Hempty. }
  assert (Hsource : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
    (mkHartMacroObservation (HTrap false (exception_code exc) fault_va) (fetch_txns ++ data_txns)) trapped mid_ram).
  { pose proof (scalar_source_fp_store_fault_from_served_data cfg irqs mtime bus h ram ram mid_ram mid_ram
      fmt rs src (sext64 imm) raw tlb1 ic1 final_tlb [] fetch_txns data_txns exc fault_va Hwait Hnone Hempty Hfp
      Hsource_fetch Hstore Hfetch_bus Hdata_bus) as Hsource.
    cbv zeta in Hsource.
    change (set_sbuf (set_icache (set_tlb h final_tlb) ic1) []) with (set_sbuf h_data []) in Hsource.
    rewrite (set_sbuf_nil_of_empty h_data Hempty) in Hsource.
    change (bus_txns_step bus (scalar_drain_txns (hart_sbuf trapped)) mid_ram mid_ram ->
      hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
        (mkHartMacroObservation (HTrap false (exception_code exc) fault_va)
          ((fetch_txns ++ data_txns) ++ scalar_drain_txns (hart_sbuf trapped)))
        (set_sbuf trapped []) mid_ram) in Hsource.
    rewrite Htrap_buf, app_nil_r in Hsource.
    assert (Hdrain : bus_txns_step bus (scalar_drain_txns []) mid_ram mid_ram) by constructor.
    specialize (Hsource Hdrain).
    replace (set_sbuf trapped []) with trapped in Hsource; [exact Hsource|].
    clear - Htrap_buf. destruct trapped; cbn in *; subst; reflexivity. }
  assert (Hdata_entry_frame : scalar_fetch_data_reg_frame sampled mid).
  { eapply scalar_fetch_data_reg_frame_trans.
    - eapply scalar_fetch_data_reg_frame_trans with (s' := fetched).
      + intros r Htlb _. exact (Hfetch_frame r Htlb).
      + apply scalar_fetch_data_reg_frame_nextpc.
    - intros r Htlb _. exact (Hdata_frame r Htlb). }
  pose proof (scalar_board_controls_from_sampled_data_frame s mid Hdata_entry_frame)
    as Hmid_control_frame.
  pose proof (scalar_board_sampled_data_register_frame s mid Hdata_entry_frame) as Hframe.
  assert (Hbody_devices : R_sail_board_devices sys mid).
  { pose proof (scalar_exact_boundary_devices _ _ _ _ Hboundary_initial) as [[Hmsip Hcmp Htime] Hsignals].
    constructor.
    - constructor; rewrite (Hframe _) by (reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. now rewrite !(Hframe _) by (reflexivity || discriminate). }
  assert (Hbody_mip : scalar_mip_software_frame (hart_csr h_data) mid).
  { apply (scalar_software_mip_frame_congr cs _ s_irq mid); [reflexivity|reflexivity| |].
    - unfold sail_mip_raw, SailIrqUpdate.r_mip.
      rewrite Hdata_entry_frame by discriminate.
      unfold sampled.
      now rewrite sample_retirement_lookup_other by reflexivity.
    - exact (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask). }
  assert (Hbody_res : R_sail_reservation (hart_reservation h_data) mid).
  { pose proof (scalar_exact_boundary_reservation _ _ _ _ Hboundary_initial) as Hreserve.
    unfold R_sail_reservation in Hreserve |- *.
    rewrite (Hframe sail_reservation_addr_reg) by (reflexivity || discriminate).
    exact Hreserve. }
  assert (Hbody_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) mid = Z_to_bv 64 0).
  { rewrite (Hframe (ST.R_bitvector_64 ST.mhartid)) by (reflexivity || discriminate).
    exact (scalar_exact_boundary_mhartid _ _ _ _ Hboundary_initial). }
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa mid))
    (MachineWord.N_to_word 1 1) = true).
  { unfold sail_r_misa in *. rewrite Hframe by (reflexivity || discriminate). exact HS. }
  assert (Hsafe : Forall scalar_ram_load_store_success (fetch_txns ++ data_txns)).
  { apply Forall_app. now split. }
  destruct (scalar_exact_board_observed_written_ram_trap_finish sys h h_data s s_irq mid step_no exc
    exception fault_va (ST.Virtaddr va) reported _ t_update t_active mid_ram (fetch_txns ++ data_txns)
    waiting final final_mem trace Hboundary_initial Hbody_mhartid Hkind Hdata Hwait Hbody_devices Hbody_mip
    Hdata_cache Hmid_control_frame Hbody_res HS_body Hepc Hsd Hmachine Hvec Hupdate Hirq_active
    (eq_sym Hreported) Hactive Hsafe Hsource Hrun)
    as (Hwaiting' & Hmem' & _ & Hround & Hboundary_final & Hcontrols_final).
  exists trapped. cbn zeta.
  split; [reflexivity|]. split; [reflexivity|].
  split; [exact Hsource|]. split; [exact Hwaiting'|]. split; [exact Hmem'|].
  split; [exact Hround|]. split; [exact Hboundary_final|].
  split; [exact Hcontrols_final|].
  unfold trapped, apply_trap, take_trap, h_data, postfetch. cbn beta zeta.
  destruct (_ && _)%bool; reflexivity.
Qed.

Theorem scalar_exact_board_observed_fp_split_store_high_translation_trap `{FloatOps}
    sys h s step_no raw fmt first walk_low pa_low mid_tlb walk_high exc
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace cause target :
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
  let w := scalar_fp_access_width fmt in
  let rs := bv_extract 15 5 raw in
  let src := bv_extract 20 5 raw in
  let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let va_high := @add_vec_int 64 va first in
  let low_bytes := firstn (Z.to_nat first) (word_to_le_bytes w (read_freg h src)) in
  let mid_ram := mem_write_bytes ram pa_low low_bytes in
  let mid_mem := mkSailPhysicalMemory rom mid_ram in
  let data_txns := walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes) ++ walk_high in
  bv_extract 0 7 raw = Z_to_bv 7 0x27 ->
  bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt ->
  fp_enabled cs = true ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk 4 raw (decode32 raw) tlb1 ic1) (ST.F_Base raw) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = false ->
  0 < first < width_bytes_Z w ->
  @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
    ST.returnM (first, width_bytes_Z w - first) ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb1 priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
  bus_txns_step bus walk_low ram ram ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccStore pa_low (Z.to_nat first) pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low (Z.to_nat first) = true ->
  translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransFault exc) ->
  bus_txns_step bus walk_high mid_ram mid_ram ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (forall exc, cause = exception_code exc ->
    let delegated := (negb (bool_decide (priv = PrivM)) &&
      bv_bit (csr_medeleg cs) (Z.to_N (exception_code exc)))%bool in
    let vec := if delegated then csr_stvec cs else csr_mtvec cs in
    (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
    (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1)) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false cause target) ->
  exists trapped,
    let sys_final := scalar_source_board_tick (scalar_source_board trapped sys mid_ram) in
    cause = exception_code exc /\ target = va_high /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false cause target) (fetch_txns ++ data_txns)) trapped mid_ram /\
    waiting = false /\ final_mem = mid_mem /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final trapped final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final trapped final /\
    scalar_board_controls_preserved s final /\
    hart_icache trapped = ic1.
Proof.
  cbn zeta.
  intros Hopcode Hwidth Hfp Hboundary Hwait Hnone Hmatched Hpaging Hsatp Hstatus Hlegal
    Hpmm Halign Hbounds Hsplit Hpaged Hsource_low Hwalk_low Hallow_low Hrange_low
    Hsource_high Hwalk_high Hepc Hsd Htrap Hrun Hobserved.
  eapply (scalar_exact_board_observed_fp_split_store_high_fault sys h s step_no raw fmt first
    walk_low pa_low mid_tlb walk_high exc _ tlb1 ic1 fetch_txns fetched t_fetch
    waiting final final_mem trace cause target); try eassumption.
  intros entry postfetch Hhart Hcache Hcontrols.
  destruct (scalar_exact_board_fp_split_store_high_fault_from_walks
    postfetch mid_tlb entry (sys_rom sys) (sys_ram sys) _
    pa_low fmt first (read_freg h (bv_extract 20 5 raw)) exc walk_low walk_high
    Hhart Hcache Hpaging Hsatp Hlegal Hcontrols
    Halign Hbounds Hsplit Hpaged
    Hsource_low Hwalk_low
    Hallow_low Hrange_low Hsource_high Hwalk_high)
    as (mid & exception & t_write & Hdata & Hdata_cache & Hframe & Hkind
      & Hstore & _ & Hbus & Hsafe & Hvirtual).
  exists mid, exception, t_write. cbn zeta in *.
  exact (conj Hdata (conj Hdata_cache (conj Hframe (conj Hkind
    (conj Hstore (conj Hbus (conj Hsafe Hvirtual))))))).
Qed.
