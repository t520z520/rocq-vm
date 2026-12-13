(** * Source replay for an integer split load: RAM or ROM low fragment, high translation fault *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions gmap.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull MacroSchedule
  SeqMacroOutcome SailMacroOutcome ICacheBoundary BoundaryOutcomeAgreement ScalarAccessGeometry
  MemComposition ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule ScalarAccessBoardControls
  ScalarAccessPointerMask
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessBoardExactPmaKnownSourceFetchMatch
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaTranslatedMmioProjection
  BoardMmioTrace
  ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighTranslationFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedRangeLoadVirtualFaultRound
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardSourceTranslationFault
  ScalarAccessSv39PageFault ScalarAccessTrapHandler Sv39EquivWalkBody ScalarAccessOrdinaryTrapHandler PmpEquiv.

Import ListNotations.
Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_integer_memory_low_high_load_translation_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists (raw : bv 32) fetch_txns tlb ic (w : AccessWidth) (signed : bool)
    from_rom pa_low tlb_mid walk_low walk_high len second exc,
    let cs := hart_csr h in
    let eff := effective_priv cs (hart_priv h) AccLoad in
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    let rs := bv_extract 15 5 raw in
    let rd := bv_extract 7 5 raw in
    let imm := bv_extract 20 12 raw in
    raw = encode_load w signed imm rs rd /\
    (w = W8 -> signed = true) /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    is_aligned va w = false /\
    translation_active cs eff = true /\
    scalar_virtual_ranges true va w = [(va, len); second] /\
    translate_addr_direct cfg cs tlb (hart_priv h) AccLoad va walk_low
      (TransOk pa_low tlb_mid) /\
    scalar_exact_board_memory_read_range from_rom cs eff pa_low len /\
    translate_addr_direct cfg cs tlb_mid (hart_priv h) AccLoad (fst second) walk_high
      (TransFault exc) /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys).

Definition scalar_exact_board_source_raw_integer_memory_low_high_load_translation_fault_input
    `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    scalar_exact_board_source_raw_integer_memory_low_high_load_translation_fault_case sys h.

Theorem scalar_exact_board_source_raw_integer_memory_low_high_load_translation_fault_step
    `{FloatOps} initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_memory_low_high_load_translation_fault_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    scalar_exact_board_source_labelled_round sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros Hmachine Hexit Htick Hcase Hrun.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct Hmachine as [(Hreach & Hcoherent & Hboundary) Hpmm_machine].
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Haligned & Hepc & Hsd & Hstatus_bits & Hvec & Hpmm).
  destruct Hcase as (Hwait & Hnone & raw & fetch_txns & tlb & ic & w & signed & from_rom & pa_low & tlb_mid
    & walk_low & walk_high & len & second & exc & Hfetch & Hbus & Hopcode & Hwidth & Hmis
    & Hactive & Hplan & Htranslate_low & Hallow_low & Htranslate_high
    & Hwalk_low & Hwalk_high).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s fetch_txns raw tlb ic (sys_ram sys) Hboundary Hpaging Hsatp Hlegal
    Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & Hfetch_ok & Hmatching).
  set (rs := bv_extract 15 5 raw) in *.
  set (rd := bv_extract 7 5 raw) in *.
  set (imm := bv_extract 20 12 raw) in *.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (eff := effective_priv cs priv AccLoad) in *.
  set (code := exception_code exc).
  set (fault_va := fst second) in *.
  set (h_read := set_icache (set_tlb h tlb) ic).
  assert (Hencoded :
    scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
      (sys_rom sys) (sys_ram sys) fetch_txns
      (FetchOk 4 (encode_load w signed imm rs rd) (decode32 (encode_load w signed imm rs rd)) tlb ic)
      (ST.F_Base (encode_load w signed imm rs rd)) tlb fetched t_fetch).
  { pose proof Hmatching as Hmatching_encoded. rewrite Hopcode in Hmatching_encoded. exact Hmatching_encoded. }
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { apply Hpmm. intros _. exact Hpmm_machine. }
  assert (Hnone_interrupt : select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None) by exact Hnone.
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  pose proof (scalar_exact_board_data_walk_routes cs (hart_priv h) tlb tlb_mid va pa_low AccLoad
    walk_low sys Hsingle Htranslate_low Hwalk_low) as Hroute_low.
  pose proof (scalar_sail_board_fault_translation_trace_success 0x80000000 0 cs tlb_mid
    priv AccLoad fault_va walk_high exc (sys_ram sys) ltac:(lia) Htranslate_high Hwalk_high)
    as Hhigh_success.
  pose proof (scalar_successful_ram_transactions_routable board walk_high (sys_ram sys)
    (sys_ram sys) Hhigh_success Hwalk_high) as Hhigh_requests.
  pose proof (scalar_sail_board_ram_trace_routes 0x80000000 walk_high sys (sys_ram sys)
    Hsingle Hhigh_requests Hwalk_high) as Hroute_high.
  replace (scalar_source_board_ram sys (sys_ram sys)) with sys in Hroute_high
    by (destruct sys; reflexivity).
  assert (Hbody : scalar_exact_board_translated_load_virtual_fault_body
    sys h_read va fault_va w tlb_mid exc
    (fun data devices => (exists reads, data = (walk_low ++ reads) ++ walk_high) /\ devices = [])).
  { intros body Hhart Hcache Hhartid Hclint Hcontrols.
    destruct Hcontrols as [Hpma Hhtif Hukte Hsse Hpbmt].
    assert (Huser : pmp_sail_priv eff = ST.User ->
      Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) body) =
        MachineWord.N_to_word 1 0).
    { intros _. exact Hukte. }
    destruct (scalar_exact_board_translated_memory_low_high_translation_fault_from_walks
      from_rom h_read sys body va pa_low w len second walk_low walk_high tlb_mid exc
      Hmis Hactive Hplan Htranslate_low Hallow_low Hsingle Htranslate_high Hwalk_low Hwalk_high
      Hroute_low Hroute_high Hhart Hcache Hpaging Hsatp Hpma Hhtif Huser Hsse Hpbmt Hlegal)
      as (mid & t_low & t_high & t_read0 & reads & ctx & fault &
        _ & _ & _ & _ & Hread & Hload & Hdata_bus & Hprojection & Hmid & Hcache_mid & Hframe &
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
    exists mid, ((walk_low ++ reads) ++ walk_high), [], exception, t_read0.
    split; [split; [now exists reads|reflexivity]|].
    exact (conj Hkind (conj Hread (conj Hload (conj Hdata_bus
      (conj Hprojection (conj Hmid (conj Hcache_mid Hframe))))))). }
  destruct (scalar_exact_board_translated_load_virtual_fault_from_fetch
    sys h s (input_step_no i) signed imm rs rd w tlb ic tlb_mid fetch_txns fetched t_fetch
    exc fault_va _ Hwidth Hboundary Hwait Hnone Hfetch_ok Hencoded Hpaging Hsatp Hstatus
    Hlegal Heffective_pmm Hbody Hepc Hsd
    (fun _ => Hstatus_bits) (Hvec code))
    as (expected & expected_trace & data_trace & devices & ((reads_low & Hdata) & Hdevices)
      & Hprojection & Hsource & Hcanonical & Hobserved & Hclock & Hnext & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hcanonical)
    as (Hwaiting & Hendpoint & Hmemory & Htrace).
  subst waiting final trace.
  set (htrap := apply_trap (set_icache (set_tlb h tlb_mid) ic) false code fault_va).
  set (sys' := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  assert (Hnext_boundary : scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' htrap expected).
  { split; [|exact (scalar_board_machine_pmm_disabled_of_controls s expected Hcontrols Hpmm_machine)].
    split.
    - eapply rt_trans; [exact Hreach|].
      destruct Hclock as [[Hsilent _ _] _].
      exact (scalar_exact_board_silent_steps_reachable _ _ Hsilent).
    - split; [|exact Hnext].
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache htrap)).
      assert (Hic : hart_icache htrap = ic).
      { unfold htrap, apply_trap.
        match goal with
        | |- context [take_trap ?csr ?mode ?pc ?irq ?code0 ?addr] =>
            destruct (take_trap csr mode pc irq code0 addr) as [[trap_mode trap_pc] trap_csr]
        end. reflexivity. }
      rewrite Hic.
      exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
        (sys_ram sys) fetch_txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(lia)
        Hcoherent Hfetch Hbus)). }
  assert (Hfetch_requests : scalar_ram_macro_requests board fetch_txns)
    by (eapply scalar_successful_ram_transactions_routable; eassumption).
  unfold scalar_ram_macro_requests in Hfetch_requests.
  assert (Hfetch_range : Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) fetch_txns).
  { eapply List.Forall_impl; [|exact Hfetch_requests]. intros t Hreq. exact (proj1 Hreq). }
  pose proof (sail_board_ram_traffic_projects_empty 0x80000000 fetch_txns Hfetch_range) as Hfetch_mmio.
  change (board_mmio_trace board fetch_txns = []) in Hfetch_mmio.
  assert (Hmmio : board_mmio_trace board (fetch_txns ++ data_trace) = devices).
  { rewrite (board_mmio_trace_app board fetch_txns data_trace), Hfetch_mmio. exact Hprojection. }
  change (hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) (bus_route_step board (MasterHart 0)) h sys
    (mkHartMacroObservation (HTrap false code fault_va) (fetch_txns ++ data_trace)) htrap sys) in Hsource.
  exists sys', htrap, (mkHartMacroObservation (HTrap false code fault_va) (fetch_txns ++ data_trace)).
  split; [exact Hmemory|]. split; [exact Hnext_boundary|].
  split.
  - split; [right; exists sys; exact Hsource|].
    destruct Hclock as [[Hsilent _ _] _]. exact Hsilent.
  - now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_raw_integer_memory_low_high_load_translation_fault_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_source_raw_integer_memory_low_high_load_translation_fault_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_raw_integer_memory_low_high_load_translation_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace Hmachine Hexit Htick
    (Hadmit sys h eq_refl Hmachine) Hrun).
Qed.
