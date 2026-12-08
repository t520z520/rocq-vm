(** * Select the successful native CLINT load register at replay time *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule BoardMmioTrace
  ScalarAccessLoadRawDecode ScalarAccessSourceBoardMacro ScalarAccessPointerMask
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockSchedule ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaRetiredBaseFetch ScalarAccessBoardExactPmaBaseClintWideLoadRetirement
  ScalarAccessBoardExactPmaCompressedClintWideLoadData ScalarAccessBoardExactPmaTimerOutcome
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaMixedPendingInterruptReplay.
From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder ScalarAccessBoardExactPmaClintAlignedLoadRegister
  ScalarAccessBoardExactPmaClintAlignedLoadPmpFault
  ScalarAccessBoardExactPmaObservedBaseClintWordLoad ScalarAccessBoardExactPmaObservedBaseClintWideLoad
  ScalarAccessBoardExactPmaDataOutcomeSchedule ScalarAccessBoardExactPmaMmioTraceReplay.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).


Definition scalar_exact_board_observed_clint_aligned_load_success_input `{FloatOps}
    initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info w signed rd rs delta,
      let raw := ST.instr_info_instbits info in
      let addr := bv_add (read_xreg h rs) delta in
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccLoad in
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i)
          waiting (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      bv_extract 0 7 raw = Z_to_bv 7 0x03 /\
      decode32 raw = Some (I_Load w signed rd rs delta) /\
      (w = W8 -> signed = true) /\
      scalar_clint_aligned_load_window addr w /\
      ~ scalar_clint_native_register_rejected addr w /\
      eff = PrivM /\
      pmp_check (csr_pmp cs) eff addr w AccLoad = true.

Theorem scalar_exact_board_observed_clint_aligned_load_success_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_timer_outcome_matcher initial_ram disk sectors
    (scalar_exact_board_observed_clint_aligned_load_success_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & w & signed & rd & rs & delta & Htyped & Hcompressed & Hop & Hdecode &
        Hwidth & (_ & Hwindow) & Hregister & Hmachine & Hallowed).
  pose proof Hrun as Hfixed.
  rewrite Hexit, Htick in Hfixed. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  assert (Hretired : sail_macro_observes_hart_outcome handle (input_step_no i) false
      s (board_memory sys) waiting trace HRetired).
  { unfold sail_macro_observes_hart_outcome.
    change (ST.register_lookup (ST.R_HartState ST.hart_state) s = ST.HART_ACTIVE tt) in Hactive.
    rewrite Hactive.
    exists (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting
      (ST.Step_Execute (ST.Retire_Success tt, info))).
    exact (conj Htyped eq_refl). }
  pose proof (scalar_clint_native_load_target_of_decoder
    (bv_add (read_xreg h rs) delta) w Hwindow Hregister) as Htarget.
  destruct w; cbn [scalar_clint_native_load_target] in Htarget; try contradiction.
  - destruct Htarget as (target & Haddr).
    rewrite Haddr in Hallowed.
    destruct (scalar_exact_board_reachable_observed_base_clint_w4_load_round target initial_ram disk sectors
      sys h s (input_step_no i) waiting final final_mem trace info signed rd rs delta Hboundary Hfixed
      Hretired ltac:(now rewrite Hactive) Hcompressed Hop Hdecode Haddr Hmachine Hallowed)
      as (fetch_txns & sys' & h' & Hmmio & Hsource & Hclock & Hnext & Hmem).
    set (txn := scalar_clint_word_load_txn target (sys_clint sys)).
    exists sys, sys', h', (mkHartMacroObservation HRetired (fetch_txns ++ [txn])), txn.
    split; [exact Hmem|].
    constructor.
    + exact Hsource.
    + apply ScalarExactBoardClintWordRead.
    + exact Hmmio.
    + reflexivity.
    + now rewrite Hexit.
    + exact Hclock.
    + exact Hnext.
  - destruct Htarget as (target & Haddr).
    rewrite Haddr in Hallowed.
    specialize (Hwidth eq_refl). subst signed.
    destruct (scalar_exact_board_reachable_observed_base_clint_w8_load_round target initial_ram disk sectors
      sys h s (input_step_no i) waiting final final_mem trace info rd rs delta Hboundary Hfixed
      Hretired ltac:(now rewrite Hactive) Hcompressed Hop Hdecode Haddr Hmachine Hallowed)
      as (fetch_txns & sys' & h' & Hmmio & Hsource & Hclock & Hnext & Hmem).
    set (txn := scalar_board_clint_w8_load_txn target (sys_clint sys)).
    exists sys, sys', h', (mkHartMacroObservation HRetired (fetch_txns ++ [txn])), txn.
    split; [exact Hmem|].
    constructor.
    + exact Hsource.
    + destruct target; [apply ScalarExactBoardTimerRead|apply ScalarExactBoardClintMsipWideRead].
    + exact Hmmio.
    + reflexivity.
    + now rewrite Hexit.
    + exact Hclock.
    + exact Hnext.
Qed.

Theorem scalar_exact_board_observed_clint_aligned_load_success_mmio_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (scalar_exact_board_observed_clint_aligned_load_success_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hinput Hrun.
  destruct (scalar_exact_board_observed_clint_aligned_load_success_outcome_matcher initial_ram disk sectors
    i sys h s waiting final final_mem trace Hboundary Hinput Hrun)
    as (sys_data & sys' & h' & observation & txn & Hmemory & Hround).
  exists sys', h', observation. split; [exact Hmemory|].
  split; [now destruct Hround|].
  eapply ScalarMmioTraceFromDataRound with (device := Some txn).
  eapply ScalarDataOutcomeTimer with (sys_data := sys_data). exact Hround.
Qed.
