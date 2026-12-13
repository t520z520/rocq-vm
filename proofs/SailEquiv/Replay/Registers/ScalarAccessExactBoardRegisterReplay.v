(** * Replay a covered Sail run with clock inputs sampled at each boundary *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness MacroScheduleTwoWayReplay DirectRelaxedBoard
  ScalarAccessBoardExactPmaClockedSourceSchedule ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaObservedFenceMasks ScalarAccessExactBoardClockedCoveredReplay
  ScalarAccessExactBoardRegisterInput ScalarAccessExactBoardRelaxedTraceReplay
  ScalarAccessExactBoardClockedRelaxedReplay.

Open Scope Z_scope.

Section RegisterReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).
Local Definition covered i s mem :=
  scalar_exact_board_covered_clocked_case initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_fence_masks_input i s mem.

Definition scalar_exact_board_register_replay_case i s mem :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  covered (scalar_exact_board_register_input s (input_step_no i)) s mem.

Theorem scalar_exact_board_schedule_replays_register_inputs
    admissible
    s mem inputs rounds sf mf sys h :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors admissible ->
  sail_macro_schedule handle
    (fun i r m => input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
      admissible (scalar_exact_board_register_input r (input_step_no i)) r m)
    s mem inputs rounds sf mf ->
  boundary (sys, h) s mem ->
  exists canonical sysf hf observations,
    let labels := map (fun round => macro_boundary_outcome (fst round)) observations in
    Forall2 scalar_board_run_inputs_agree canonical inputs /\
    scalar_exact_board_relaxed_trace_schedule sys h observations sysf hf /\
    source_outcome_schedule scalar_exact_board_clocked_source_step (sys, h)
      canonical labels (sysf, hf) /\
    sail_schedule_outcomes handle s mem inputs rounds labels /\
    boundary (sysf, hf) sf mf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf.
Proof.
  intros Hmatch Hrun Hstart.
  destruct (scalar_exact_board_schedule_samples_register_inputs initial_ram disk sectors admissible
    s mem inputs rounds sf mf Hrun) as (canonical & Hsteps & Hclocked).
  destruct (scalar_exact_board_sail_schedule_in_relaxed_trace initial_ram disk sectors admissible
    s mem canonical rounds sf mf sys h Hmatch Hclocked Hstart)
    as (sysf & hf & observations & Htrace & Hsource & Hlabels & Hfinal & Hrelaxed).
  pose proof (sail_schedule_outcomes_with_agreeing_run_inputs handle
    s mem canonical rounds _ inputs Hlabels Hsteps) as Hactual.
  exists canonical, sysf, hf, observations.
  exact (conj Hsteps (conj Htrace (conj Hsource (conj Hactual (conj Hfinal Hrelaxed))))).
Qed.

Theorem scalar_exact_board_covered_schedule_replays_register_inputs
    s mem inputs rounds sf mf sys h :
  sail_macro_schedule handle scalar_exact_board_register_replay_case s mem inputs rounds sf mf ->
  boundary (sys, h) s mem ->
  exists canonical sysf hf observations,
    let labels := map (fun round => macro_boundary_outcome (fst round)) observations in
    Forall2 scalar_board_run_inputs_agree canonical inputs /\
    scalar_exact_board_relaxed_trace_schedule sys h observations sysf hf /\
    source_outcome_schedule scalar_exact_board_clocked_source_step (sys, h)
      canonical labels (sysf, hf) /\
    sail_schedule_outcomes handle s mem inputs rounds labels /\
    boundary (sysf, hf) sf mf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf.
Proof.
  apply scalar_exact_board_schedule_replays_register_inputs.
  apply scalar_exact_board_source_labelled_matcher_union.
  - apply scalar_exact_board_covered_clocked_matcher.
  - apply scalar_exact_board_observed_fence_masks_source_matcher.
Qed.
End RegisterReplay.
