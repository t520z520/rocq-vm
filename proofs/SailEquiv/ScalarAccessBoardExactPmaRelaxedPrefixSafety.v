(** Transfer safety of relaxed transaction traces to every admitted Sail boundary. *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM Interface.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness DirectRelaxedBoard
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaMmioTraceReplay ScalarAccessBoardExactPmaMmioRelaxedTrace
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaSourceLabelledPrefixSafety.

Open Scope Z_scope.

Section RelaxedPrefixSafety.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Notation board := ScalarAccessBoardExactPmaMmioTraceReplay.board.
Local Notation handle := ScalarAccessBoardExactPmaMmioTraceReplay.handle.
Local Notation memory := ScalarAccessBoardExactPmaMmioTraceReplay.board_memory.
Local Notation boundary := (scalar_exact_board_machine_pmm_boundary initial_ram disk sectors).

Lemma scalar_exact_board_source_labelled_schedule_has_relaxed_trace
    sys h observations sysf hf :
  scalar_exact_board_source_labelled_schedule sys h observations sysf hf ->
  scalar_exact_board_mmio_relaxed_trace_schedule sys h observations sysf hf.
Proof.
  induction 1 as [sys h | sys h observation sys1 h1 tail sysf hf Hround _ IH].
  - constructor.
  - econstructor; [exact (scalar_exact_board_source_labelled_round_has_relaxed_trace
      sys h observation sys1 h1 Hround)|exact IH].
Qed.

Theorem scalar_exact_board_mmio_relaxed_safety_at_all_prefixes admissible
    (safe : ST.regstate -> SailPhysicalMemory -> list (HartMacroObservation * list BusTxn) -> Prop) :
  let reset := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let reset_regs := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors admissible ->
  (forall sys h regs observations,
    clos_refl_trans SysState (relaxed_sail_board_step board) reset sys ->
    scalar_exact_board_mmio_relaxed_trace_schedule reset scalar_board_reset_hart observations sys h ->
    boundary sys h regs -> safe regs (memory sys) observations) ->
  forall inputs rounds final mem labels,
    sail_macro_schedule handle admissible reset_regs (memory reset) inputs rounds final mem ->
    sail_schedule_outcomes handle reset_regs (memory reset) inputs rounds labels ->
    exists observations,
      labels = map (fun round => macro_boundary_outcome (fst round)) observations /\
      forall n,
        let '(sp, bp) := sail_prefix_endpoint n reset_regs (memory reset) rounds in
        safe sp bp (firstn n observations).
Proof.
  intros reset reset_regs Hmatch Hsafe inputs rounds final mem labels Hrun Hlabels.
  eapply (scalar_exact_board_source_labelled_safety_at_all_prefixes
    initial_ram disk sectors admissible safe).
  - now apply scalar_exact_board_source_labelled_matcher_from_mmio.
  - intros sys h regs observations Hboard Htrace Hboundary.
    apply (Hsafe sys h regs observations Hboard); [|exact Hboundary].
    now apply scalar_exact_board_source_labelled_schedule_has_relaxed_trace.
  - exact Hrun.
  - exact Hlabels.
Qed.

End RelaxedPrefixSafety.
