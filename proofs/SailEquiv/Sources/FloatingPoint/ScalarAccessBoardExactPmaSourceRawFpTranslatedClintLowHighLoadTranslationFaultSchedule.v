(** Source replay for a raw FLD with an accepted low CLINT read followed by a high translation fault. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps Decode PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus BoundaryOutcomeAgreement SeqMacroOutcome MacroSchedule
  ScalarAccessFpLoadExecution ScalarAccessPointerMask ScalarAccessBoardExactPmaRawFpLoadVirtualFault
  ScalarAccessBoardExactPmaKnownSourceFetchMatch ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaFetchCoherence ICacheBoundary ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessSourceRamTrace BoardMmioTrace ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStore ScalarAccessBoardRamPma
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaTranslatedFpLoadAccessFaultRound
  ScalarAccessRawFpMemoryEncoding ScalarAccessBoardExactPmaRvcFpClintLowHighTranslationFaultBodyCallback
  ScalarAccessBoardExactPmaRawFpRoutedVirtualLoadFaultRound
  ScalarAccessBoardSourceTranslationFault ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaBoundary.

Open Scope Z_scope.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv ClockBridge PCBridge
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan ClintEquiv_Profile
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessDirectTranslationCache ScalarAccessSourceTranslation
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighTranslationFaultFromWalk
  ScalarAccessBoardExactPmaClintTranslatedSplitLoadProjection
  ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessBoardSourceTranslationFault
  ScalarAccessSv39PageFault ScalarAccessTrapHandler Sv39EquivWalkBody ScalarAccessOrdinaryTrapHandler BoardMmioTrace.

Import ListNotations.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_fp_translated_clint_low_high_load_translation_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists raw fetch_txns tlb ic pa_low second walk_low walk_high tlb_mid exc,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    bv_extract 0 7 raw = Z_to_bv 7 0x07 /\
    bv_extract 12 3 raw = scalar_fp_mem_funct3 Fp64 /\
    let rs := bv_extract 15 5 raw in
    let imm := bv_extract 20 12 raw in
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccLoad in
    is_aligned va W8 = false /\
    translation_active cs eff = true /\
    scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) /\
    scalar_uniform_width pa_low 4%nat = W4 /\
    scalar_clint_window pa_low 4 /\
    ~ scalar_clint_native_register_rejected pa_low W4 /\
    pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true /\
    translate_addr_direct cfg cs tlb_mid priv AccLoad (fst second) walk_high
      (TransFault exc) /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys).

Definition scalar_exact_board_source_raw_fp_translated_clint_low_high_load_translation_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h, R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_fp_translated_clint_low_high_load_translation_fault_case sys h.

Theorem scalar_exact_board_source_raw_fp_translated_clint_low_high_load_translation_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_raw_fp_translated_clint_low_high_load_translation_fault_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' observation,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h observation sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome observation).
Proof.
  intros [(Hreach & Hcoherent & Hboundary) HpmmM] Hexit Htick Hcase Hrun.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Haligned_pc & Hepc & Hsd & Hstatus_bits & Hvec & Hpmm).
  destruct Hcase as (Hwait & Hnone & Hfp & raw & fetch_txns & tlb & ic & pa_low & second
    & walk_low & walk_high & tlb_mid & exc & Hfetch & Hfetch_bus & Hopcode & Hwidth
    & Hmis & Hactive & Hplan & Htranslation_low & Hwidth_low & Hwindow_low & Haccept_low & Hallow_low
    & Htranslation_high & Hwalk_low & Hwalk_high).
  set (rs := bv_extract 15 5 raw).
  set (imm := bv_extract 20 12 raw).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccLoad).
  set (fault_va := fst second).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule sys h s fetch_txns raw tlb ic
    (sys_ram sys) Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned_pc Hfetch Hfetch_bus)
    as (_ & fetched & t_fetch & Hfetch_safe & Hmatch).
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  set (h_read := set_icache (set_tlb h tlb) ic).
  pose proof (scalar_exact_board_data_walk_routes cs priv tlb tlb_mid va pa_low AccLoad
    walk_low sys Hsingle Htranslation_low Hwalk_low) as Hroute_low.
  pose proof (scalar_sail_board_fault_translation_trace_success 0x80000000 0 cs tlb_mid
    priv AccLoad fault_va walk_high exc (sys_ram sys) ltac:(lia) Htranslation_high Hwalk_high)
    as Hhigh_success.
  pose proof (scalar_successful_ram_transactions_routable board walk_high (sys_ram sys)
    (sys_ram sys) Hhigh_success Hwalk_high) as Hhigh_requests.
  pose proof (scalar_sail_board_ram_trace_routes 0x80000000 walk_high sys (sys_ram sys)
    Hsingle Hhigh_requests Hwalk_high) as Hroute_high.
  replace (scalar_source_board_ram sys (sys_ram sys)) with sys in Hroute_high
    by (destruct sys; reflexivity).
  assert (Hbody : forall body,
    let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
    R_hart h_read body ->
    R_scalar_direct_translation_cache tlb body ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0 ->
    R_clint_hart_zero (sys_clint sys) body ->
    scalar_exact_board_sv39_controls 0x80000000 body ->
    exists translated data devices exception tread,
      (exists value, board_mmio_trace board data = [(BusLoad pa_low W4 RData, BusOk value)]) /\
      scalar_address_exception exc exception /\
      sail_run handle (Sail.vmem_read_addr (ST.Virtaddr va) 8 (ST.Load ST.Data) ai false false false)
        (body, board_memory sys) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated,
          scalar_address_exception_context exception fault_va, sail_pc translated)))
        (translated, board_memory sys) tread /\
      load_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 data
        (LoadFault exc fault_va tlb_mid) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) data sys sys /\
      board_mmio_trace board data = devices /\
      R_hart (set_icache (set_tlb h tlb_mid) ic) translated /\
      R_scalar_direct_translation_cache tlb_mid translated /\
      (forall r, r <> ST.R_vector_64_option_TLB_Entry ST.tlb ->
        ST.register_lookup r translated = ST.register_lookup r body)).
  { intros body ai Hhart Hcache Hhartid Hclint Hcontrols.
    destruct Hcontrols as [Hpma Hhtif Hukte Hsse Hpbmt].
    assert (Huser : pmp_sail_priv eff = ST.User ->
      Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) body) =
        MachineWord.N_to_word 1 0).
    { intros _. exact Hukte. }
    destruct (scalar_exact_board_clint_translated_first_load_high_translation_fault_from_walks
      h_read sys body va pa_low second walk_low walk_high tlb_mid exc
      Hmis Hactive Hplan Htranslation_low Hwidth_low Hwindow_low Haccept_low Hallow_low Htranslation_high Hwalk_low Hwalk_high
      Hroute_low Hroute_high Hhart Hcache Hpaging Hsatp Hhartid Hclint Hpma Hhtif
      Huser Hsse Hpbmt Hlegal)
      as (mid & t_low & t_high & t_read0 & value & ctx & fault &
        _ & _ & _ & _ & Hread & Hload & Hbus & Hmid & Hcache_mid & Hframe &
        Hbits & Haddr & Hgva & Hfault & Hctx).
    assert (Hwalk_bits : Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap ctx) =
      Z_to_bv 6 (exception_code (sv39_walk_exception AccLoad fault))).
    { rewrite Hfault. exact Hbits. }
    destruct (scalar_sv39_fault_context_outcome true fault ctx fault_va Hwalk_bits Haddr)
      as [Htag _].
    destruct Hctx as [tag Hctx].
    rewrite Hctx in Htag.
    change (tag = scalar_fault_type true (scalar_sv39_is_page_fault fault)) in Htag.
    set (exception := scalar_fault_type true (scalar_sv39_is_page_fault fault)).
    assert (Hkind : scalar_address_exception exc exception).
    { rewrite <- Hfault. unfold exception. destruct fault; constructor. }
    rewrite Hctx, Htag in Hread. fold exception in Hread.
    set (served := (BusLoad pa_low W4 RData, BusOk value) : BusTxn).
    set (data_txns := walk_low ++ served :: walk_high).
    assert (Hlow_mmio : board_mmio_trace board walk_low = []).
    { exact (scalar_exact_board_data_walk_projects_no_mmio cs priv tlb tlb_mid va pa_low
        AccLoad walk_low (sys_ram sys) Htranslation_low Hwalk_low). }
    assert (Hhigh_mmio : board_mmio_trace board walk_high = []).
    { exact (scalar_exact_board_failed_load_walk_projects_no_mmio cs priv tlb_mid fault_va
        walk_high exc (sys_ram sys) Htranslation_high Hwalk_high). }
    assert (Hprojection : board_mmio_trace board data_txns = [served]).
    { unfold data_txns, served.
      pose proof (scalar_exact_board_clint_split_read_projection [] walk_low walk_high []
        pa_low value eq_refl Hlow_mmio Hhigh_mmio Hwindow_low) as Hproject.
      now rewrite app_nil_r in Hproject. }
    exists mid, data_txns, [served], exception, t_read0.
    split; [now exists value|].
    exact (conj Hkind (conj Hread (conj Hload (conj Hbus
      (conj Hprojection (conj Hmid (conj Hcache_mid Hframe))))))). }
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { apply Hpmm. intros _. exact HpmmM. }
  set (code := exception_code exc).
  set (htrap := apply_trap (set_icache (set_tlb h tlb_mid) ic) false code fault_va).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  destruct (@scalar_exact_board_raw_fp_routed_virtual_load_fault_from_fetch SailFloatOps
    sys h s (input_step_no i) raw Fp64 tlb ic tlb_mid fetch_txns fetched t_fetch exc fault_va _
    Hopcode Hwidth Hfp Hboundary Hwait Hnone Hfetch_safe Hmatch Hpaging Hsatp Hstatus Hlegal
    Heffective_pmm Hbody Hepc Hsd (fun _ => Hstatus_bits) (Hvec code))
    as (expected & expected_trace & data_trace & devices & _ & _
      & Hsource & Hcanonical & Hobserved & Hclock & Hnext & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hcanonical)
    as (Hwaiting & Hendpoint & Hmemory & Htrace).
  subst expected expected_trace.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h (sys_ram sys)
    fetch_txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(split; [reflexivity | apply Z.le_refl])
    Hcoherent Hfetch Hfetch_bus)) as Hcoherent_fetch.
  assert (Hnext_boundary : @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys_final htrap final).
  { split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM)].
    split.
    - eapply rt_trans; [exact Hreach|].
      destruct Hclock as [[Hschedule _ _] _].
      exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hschedule).
    - split; [|exact Hnext].
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache htrap)).
      assert (Htrap_cache : forall hs irq trap_code tval,
          hart_icache (apply_trap hs irq trap_code tval) = hart_icache hs).
      { intros hs irq trap_code tval. unfold apply_trap.
        destruct (take_trap (hart_csr hs) (hart_priv hs) (hart_pc hs)
          irq trap_code tval) as [[trap_mode trap_pc] trap_csr]. reflexivity. }
      unfold htrap. rewrite Htrap_cache. exact Hcoherent_fetch. }
  exists sys_final, htrap, (mkHartMacroObservation (HTrap false code fault_va) (fetch_txns ++ data_trace)).
  split; [exact Hmemory|]. split; [exact Hnext_boundary|].
  split.
  - split; [right; exists sys; exact Hsource|].
    destruct Hclock as [[Hsilent _ _] _]. exact Hsilent.
  - now rewrite Hexit, Hwaiting.
Qed.

Theorem scalar_exact_board_source_raw_fp_translated_clint_low_high_load_translation_fault_matcher
    initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_translated_clint_low_high_load_translation_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_fp_translated_clint_low_high_load_translation_fault_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
