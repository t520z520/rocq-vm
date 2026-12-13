(** * Observed replay of aligned translated CLINT load faults *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchTotal.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  BoardMmioTrace ScalarAccessLoadRawDecode ScalarAccessSourceBoardMacro
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessActiveFetchInstructionBits ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaClintNarrowLoadFault ScalarAccessBoardExactPmaClintNarrowFaultRound.

From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import ScalarAccessStoreRawDecode
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintNarrowWindowRound
  ScalarAccessBoardExactPmaClintAlignedStorePmpRound.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintAlignedRejectedStoreVirtual
  ScalarAccessBoardExactPmaClintNarrowWindowRound
  ScalarAccessBoardExactPmaClintAlignedRejectedStoreRound.

From Stdlib Require Import Relations.Relation_Operators.
From RocqVMProofs.SailEquiv Require Import PCBridge ClockBridge IrqEquivUpdateFull ICacheBoundary SailRunDeterminism
  ScalarAccessPointerMask ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardControls
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardMachinePmmFramedChain ScalarAccessTranslatedAlignment
  ScalarAccessBoardExactPmaClintApertureEdges ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaCompressedClintTranslatedAcceptedFirstLoadHighFaultRound
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder.

From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  BoardMmioTrace ScalarAccessLoadRawDecode ScalarAccessSourceBoardMacro
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessActiveFetchInstructionBits ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaObservedCompressedTrapFetch ScalarAccessRvcOrdinaryLoadDecode ScalarAccessRvcOrdinaryStoreDecode.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaCompressedClintAlignedStorePmpRound.

From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintAlignedRejectedStoreVirtual
  ScalarAccessBoardExactPmaClintNarrowWindowRound
  ScalarAccessBoardExactPmaCompressedClintAlignedRejectedStoreRound.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_compressed_clint_translated_accepted_first_load_high_fault_input `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fault_priv context fault_pc,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      ST.instr_info_compressed info = true /\
      forall half, ST.instr_info_instbits info = bv_zero_extend 32 half ->
      let raw := zext32 half in
      let encoding := rvc_ordinary_load_encoding half in
      let w := rvc_load_width encoding in
      let rs := rvc_load_base encoding in
      let imm := rvc_load_offset encoding in
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccLoad in
      let va := bv_add (read_xreg h rs) (sext64 imm) in
      rvc_ordinary_load_bits half /\
      w = W8 /\
      is_aligned va W8 = false /\
      translation_active cs eff = true /\
      (forall fetch_txns tlb ic fetched t_fetch,
        scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) fetch_txns (FetchOk 2 raw (decode16 half) tlb ic)
          (ST.F_RVC half) tlb fetched t_fetch ->
        exists pa_low pa_high tlb_mid tlb' walk_low walk_high second,
          scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
          translate_addr_direct cfg cs tlb (hart_priv h) AccLoad va walk_low (TransOk pa_low tlb_mid) /\
          scalar_uniform_width pa_low 4%nat = W4 /\
          scalar_clint_window pa_low 4 /\
          ~ scalar_clint_native_register_rejected pa_low W4 /\
          pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true /\
          translate_addr_direct cfg cs tlb_mid (hart_priv h) AccLoad (fst second) walk_high
            (TransOk pa_high tlb') /\
          scalar_clint_window pa_high 4 /\
          (pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true ->
            scalar_clint_native_register_rejected pa_high W4) /\
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low
            (sys_ram sys) (sys_ram sys) /\
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high
            (sys_ram sys) (sys_ram sys)).

Theorem scalar_exact_board_observed_compressed_clint_translated_accepted_first_load_high_fault_mmio_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (scalar_exact_board_observed_compressed_clint_translated_accepted_first_load_high_fault_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & fault_priv & context & fault_pc & Htyped & Hcompressed & Hroute_admit).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup (ST.R_HartState ST.hart_state) s = ST.HART_ACTIVE tt) in Hactive.
  set (trap := ST.ExceptionContext_trap context).
  set (cause := uint (Sail.exceptionType_bits_forwards trap)).
  set (address := Sail.tval (Sail.xtval_exception_value trap (ST.ExceptionContext_excinfo context))).
  assert (Hobserve : sail_macro_observes_hart_outcome handle (input_step_no i) false
    s (board_memory sys) waiting trace (HTrap false cause address)).
  { unfold sail_macro_observes_hart_outcome; rewrite Hactive.
    eexists. split; [exact Htyped|reflexivity]. }
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace cause address
    (ST.Trap (fault_priv, context, fault_pc)) info (proj1 Hboundary) Hrun Hobserve
    ltac:(now rewrite Hactive) Hcompressed)
    as (Hwait & half & fetch_txns & tlb & ic & fetched & t_fetch & Hbits & Hmatching & _).
  destruct (Hroute_admit half Hbits) as (Hform & Hwidth & Hmis & Hactive_page & Htranslated).
  set (encoding := rvc_ordinary_load_encoding half) in *.
  set (w := rvc_load_width encoding) in *.
  set (rs := rvc_load_base encoding) in *.
  set (imm := rvc_load_offset encoding) in *.
  destruct (Htranslated fetch_txns tlb ic fetched t_fetch Hmatching)
    as (pa_low & pa_high & tlb_mid & tlb' & walk_low & walk_high & second &
        Hplan & Hsrc_low & Hwidth_low & Hwindow_low & Haccept & Hallow_low &
        Hsrc_high & Hwindow_high & Hreject & Hwalk_low & Hwalk_high).
  destruct Hboundary as ((Hreach & Hcoherent & Hexact) & Hpmm_machine).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hexact)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & Hepc & Hsd & Hstatus_bits & Hvec & Hpmm).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s (input_step_no i) waiting
    final final_mem trace cause address Hexact Hwait Hrun Hobserve) as Hnone.
  pose proof Hmatching as (Hsource_fetch & Hfetch_bus & _ & _ & _ & _ & _).
  pose proof (scalar_exact_board_fetch_trace_success h (sys_ram sys) fetch_txns _ Hsource_fetch Hfetch_bus)
    as Hfetch_ok.
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccLoad).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (code := exception_code ExcLoadAccessFault).
  set (fault_va := fst second).
  set (htrap := apply_trap (set_icache (set_tlb h tlb') ic) false code fault_va).
  set (sys' := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  set (allowed := pmp_check (csr_pmp cs) eff pa_high W4 AccLoad).
  set (suffix := if allowed then [scalar_clint_window_load_fault_txn pa_high W4] else []).
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { apply Hpmm. intros _. exact Hpmm_machine. }
  destruct (scalar_exact_board_compressed_clint_translated_accepted_first_load_high_fault_from_fetch
    sys h s (input_step_no i) half tlb ic pa_low pa_high tlb_mid tlb' fetch_txns
    walk_low walk_high fetched t_fetch second
    Hform Hexact Hwait Hnone Hfetch_ok Hmatching Hpaging Hsatp Hstatus Hlegal Heffective_pmm
    Hwidth Hmis Hactive_page Hplan Hsrc_low Hwidth_low Hwindow_low Haccept Hallow_low Hsrc_high
    Hwindow_high Hreject Hwalk_low Hwalk_high Hepc Hsd (fun _ => Hstatus_bits) (Hvec code))
    as (expected & expected_trace & v & Hsource & Hcanonical & Hobserved & Hclock & Hnext & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hcanonical)
    as (Hwaiting & Hendpoint & Hmemory & Htrace).
  subst expected expected_trace.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h (sys_ram sys)
    fetch_txns 2 (zext32 half) (decode16 half) tlb ic
    (sys_ram sys) ltac:(split; [reflexivity | apply Z.le_refl]) Hcoherent Hsource_fetch Hfetch_bus)) as Hcoherent_fetch.
  assert (Hnext_boundary : scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' htrap final).
  { split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm_machine)].
    split.
    - eapply rt_trans; [exact Hreach|].
      destruct Hclock as [[Hschedule _ _] _].
      exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
    - split; [|exact Hnext].
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache htrap)).
      unfold htrap, apply_trap, take_trap. cbn beta zeta.
      destruct (negb _ && _)%bool; exact Hcoherent_fetch. }
  assert (Hfetch_requests : scalar_ram_macro_requests board fetch_txns)
    by (eapply scalar_successful_ram_transactions_routable; eassumption).
  assert (Hfetch_range : Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) fetch_txns).
  { eapply Forall_impl; [|exact Hfetch_requests]. intros t Hreq. exact (proj1 Hreq). }
  pose proof (sail_board_ram_traffic_projects_empty 0x80000000 fetch_txns Hfetch_range) as Hfetch_mmio.
  change (board_mmio_trace board fetch_txns = []) in Hfetch_mmio.
  set (served := (BusLoad pa_low W4 RData, BusOk v) : BusTxn).
  set (data_trace := walk_low ++ served :: walk_high ++ suffix).
  assert (Hproject_low : board_mmio_trace board [served] = [served]).
  { exact (scalar_exact_board_clint_singleton_load_projection pa_low W4 (BusOk v) Hwindow_low). }
  assert (Hproject_high : board_mmio_trace board (walk_high ++ suffix) = suffix).
  { exact (scalar_exact_board_clint_translated_load_fault_projection cs priv tlb_mid tlb'
      fault_va pa_high W4 walk_high (sys_ram sys) Hsrc_high Hwalk_high Hwindow_high). }
  assert (Hmmio : board_mmio_trace board (fetch_txns ++ data_trace) = served :: suffix).
  { unfold data_trace. rewrite board_mmio_trace_app, Hfetch_mmio.
    transitivity (board_mmio_trace board (served :: walk_high ++ suffix)).
    - exact (scalar_exact_board_translated_data_mmio_suffix cs priv tlb tlb_mid va pa_low AccLoad
        walk_low (served :: walk_high ++ suffix) (sys_ram sys) Hsrc_low Hwalk_low).
    - change (board_mmio_trace board ([served] ++ (walk_high ++ suffix)) = served :: suffix).
      now rewrite board_mmio_trace_app, Hproject_low, Hproject_high. }
  change (hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
    (bus_route_step board (MasterHart 0)) h sys
    (mkHartMacroObservation (HTrap false code fault_va) (fetch_txns ++ data_trace)) htrap sys) in Hsource.
  exists sys', htrap, (mkHartMacroObservation (HTrap false code fault_va) (fetch_txns ++ data_trace)).
  split; [exact Hmemory|]. split; [exact Hnext_boundary|].
  assert (Hserved : Forall scalar_mmio_served_data_read [served]) by (constructor; [exact I|constructor]).
  unfold suffix in Hmmio. destruct allowed.
  - eapply ScalarMmioTraceLoadFaultWithTval with (prefix := [served]) (fault := pa_high) (width := W4)
      (tval := fault_va).
    + exact Hsource.
    + exact Hserved.
    + exact Hmmio.
    + reflexivity.
    + now rewrite Hexit, Hwaiting.
    + exact Hclock.
  - eapply ScalarMmioTraceReadPrefixFault with (prefix := [served]) (fault := fault_va).
    + exact Hsource.
    + exact Hserved.
    + exact Hmmio.
    + reflexivity.
    + now rewrite Hexit, Hwaiting.
    + exact Hclock.
Qed.
