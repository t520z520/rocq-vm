(** * Reflect an observed high-fragment FLW or FLD translation trap at the exact board boundary *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps PMP.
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

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedFpRoutedVirtualFault
  ClintEquiv_Profile
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighTranslationFaultFromWalk
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaDataWalkRouteTotal
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder ScalarAccessBoardSourceTranslationFault
  ScalarAccessBoardExactPmaLoadTranslationContext ScalarAccessSv39PageFault
  ScalarAccessTrapHandler.

Theorem scalar_exact_board_observed_fp_split_load_high_translation_trap `{FloatOps}
    sys h s step_no raw fmt first second walk_low pa_low mid_tlb walk_high exc
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace cause target :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := bus_route_step board (MasterHart 0) in
  let ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let w := scalar_fp_access_width fmt in
  let rs := bv_extract 15 5 raw in
  let rd := bv_extract 7 5 raw in
  let imm := bv_extract 20 12 raw in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let va_high := @add_vec_int 64 va first in
  bv_extract 0 7 raw = Z_to_bv 7 0x07 ->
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
  w = W8 ->
  is_aligned va W8 = false ->
  0 < first < width_bytes_Z w ->
  @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
    ST.returnM (first, width_bytes_Z w - first) ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  first = 4 ->
  fst second = va_high ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb1 priv AccLoad va walk_low (TransOk pa_low mid_tlb) ->
  bus_txns_step ram_bus walk_low ram ram ->
  bus_txns_step bus walk_low sys sys ->
  scalar_uniform_width pa_low 4%nat = W4 ->
  scalar_clint_window pa_low 4 ->
  ~ scalar_clint_native_register_rejected pa_low W4 ->
  pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true ->
  translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk_high (TransFault exc) ->
  bus_txns_step ram_bus walk_high ram ram ->
  bus_txns_step bus walk_high sys sys ->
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
  exists trapped reads_low,
    let sys_final := scalar_source_board_tick (scalar_source_board trapped sys ram) in
    cause = exception_code exc /\ target = va_high /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
      (mkHartMacroObservation (HTrap false cause target) (fetch_txns ++ ((walk_low ++ reads_low) ++ walk_high))) trapped sys /\
    waiting = false /\ final_mem = mem /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final trapped final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final trapped final /\
    scalar_board_controls_preserved s final /\
    hart_icache trapped = ic1.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus ram_bus cs priv eff w rs rd imm va va_high Hopcode Hwidth Hfp Hboundary
    Hwait Hnone Hmatched Hpaging Hsatp Hstatus Hlegal Hpmm Hmis Hbounds Hsplit Hpaged Hfirst Hfault_va
    Hfst_va Hactive Hsource_low Hwalk_low Hroute_low Hwidth_low Hwindow_low Haccept Hallow_low Hsource_high
    Hwalk_high Hroute_high Hepc Hsd Htrap Hrun Hobserved.
  set (shape := fun txns : list BusTxn =>
    exists reads_low, txns = (walk_low ++ reads_low) ++ walk_high).
  assert (Hcanonical : forall entry,
    let postfetch := set_icache (set_tlb h tlb1) ic1 in
    let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb1 entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    R_clint_hart_zero (sys_clint sys) entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tlb2 exception data_txns t_read,
      shape data_txns /\
      scalar_address_exception exc exception /\
      load_scalar_using translate_addr_direct cfg cs priv [] tlb1 va w data_txns
        (LoadFault exc va_high tlb2) /\
      bus_txns_step bus data_txns sys sys /\
      Forall scalar_ram_load_store_success data_txns /\
      R_hart (set_tlb postfetch tlb2) body /\
      R_scalar_direct_translation_cache tlb2 body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle
        (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
        (entry, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context exception va_high, sail_pc body)))
        (body, mem) t_read).
  { intros entry postfetch ai Hpostfetch Hentry_cache Hentry_controls Hentry_clint Hentry_mhartid.
    assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
    destruct Hentry_controls as [Hentry_pma Hentry_htif Hentry_ukte Hentry_sse Hentry_pbmt].
    pose proof (scalar_direct_success_translation_load_store_trace cfg cs tlb1 priv AccLoad va walk_low pa_low
      mid_tlb Hsource_low) as Hsafe_low.
    pose proof Hsource_high as Hwalk_high_source.
    rewrite <- Hfst_va in Hwalk_high_source.
    pose proof (scalar_sail_board_fault_translation_trace_success 0x80000000 0 cs mid_tlb priv
      AccLoad (fst second) walk_high exc ram Hsize Hwalk_high_source Hwalk_high) as Hsafe_high.
    set (local_ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
    destruct (scalar_exact_board_clint_translated_first_load_high_translation_fault_from_walks
      postfetch sys entry va pa_low second walk_low walk_high mid_tlb exc
      Hbounds Hactive Hfirst Hsource_low Hwidth_low Hwindow_low Haccept Hallow_low Hwalk_high_source
      Hwalk_low Hwalk_high Hroute_low Hroute_high Hpostfetch Hentry_cache Hpaging Hsatp
      Hentry_mhartid Hentry_clint Hentry_pma Hentry_htif (fun _ => Hentry_ukte)
      Hentry_sse Hentry_pbmt Hlegal)
      as (mid & t_low & t_high & t_virtual & value & context & fault & Htranslate_low &
        Htranslate_high & Htrace_low & Htrace_high & Hvirtual & Hload & Hdata_bus &
        Hmid & Hcache_mid & Hframe_mid & Hbits & Haddr & Hgva & Hfault & Hctx).
    destruct Hctx as [tag Hctx].
    assert (Hwalk_bits : Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
      Z_to_bv 6 (exception_code (sv39_walk_exception AccLoad fault))).
    { rewrite Hfault. exact Hbits. }
    assert (Haddr_va : ST.ExceptionContext_excinfo context = va_high).
    { rewrite <- Hfst_va. exact Haddr. }
    destruct (scalar_sv39_fault_context_outcome true fault context va_high Hwalk_bits Haddr_va)
      as [Htag _].
    rewrite Hctx in Htag.
    change (tag = scalar_fault_type true (scalar_sv39_is_page_fault fault)) in Htag.
    set (exception := scalar_fault_type true (scalar_sv39_is_page_fault fault)).
    assert (Hkind : scalar_address_exception exc exception).
    { rewrite <- Hfault. unfold exception. destruct fault; constructor. }
    rewrite Hctx, Htag in Hvirtual. fold exception in Hvirtual.
    rewrite Hfst_va in Hvirtual.
    rewrite Hfst_va in Hload.
    change (load_scalar_using translate_addr_direct cfg cs priv [] tlb1 va W8
      (walk_low ++ (BusLoad pa_low W4 RData, BusOk value) :: walk_high)
      (LoadFault exc va_high mid_tlb)) in Hload.
    set (served := (BusLoad pa_low W4 RData, BusOk value) : BusTxn).
    set (data_txns := walk_low ++ served :: walk_high).
    exists mid, mid_tlb, exception, data_txns, t_virtual.
    split; [exists [served]; unfold shape, data_txns, served; rewrite <- app_assoc; reflexivity|].
    split; [exact Hkind|].
    split.
    { unfold data_txns, served. rewrite Hmis. exact Hload. }
    split; [exact Hdata_bus|].
    split.
    { unfold data_txns, served. apply Forall_app. split; [exact Hsafe_low|].
      constructor; [split; [exact I|exists value; reflexivity]|exact Hsafe_high]. }
    split.
    { change (R_hart (set_tlb (set_icache (set_tlb h tlb1) ic1) mid_tlb) mid).
      exact Hmid. }
    split; [exact Hcache_mid|].
    split; [exact Hframe_mid|].
    change (sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) local_ai false false false)
      (entry, mem)
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg mid,
        scalar_address_exception_context exception va_high, sail_pc mid)))
      (mid, mem) t_virtual).
    unfold scalar_address_exception_context.
    rewrite Hmis. exact Hvirtual. }
  destruct (scalar_exact_board_observed_fp_load_from_routed_virtual_fault
    sys h s step_no raw fmt exc va_high shape
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace cause target
    Hopcode Hwidth Hfp Hboundary Hwait Hnone Hmatched Hpaging Hsatp Hstatus Hlegal Hpmm
    Hcanonical Hepc Hsd Htrap Hrun Hobserved)
    as (trapped & data_txns & Hcause & Htarget & (reads_low & ->) & Hround).
  exists trapped, reads_low.
  exact (conj Hcause (conj Htarget Hround)).
Qed.
