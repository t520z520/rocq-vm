(** * Exact suffix outcome labels for an observed prefix and suffix replay *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness
  ScalarAccessBoardExactPmaMmioTraceReplay ScalarAccessBoardExactPmaMmioPrefixOutcomes.

Import ListNotations.

Lemma sail_schedule_outcomes_append_at_endpoint {B}
    (handle : effect_handler_on (ST.regstate * B)) admissible
    s mem prefix prefix_boundaries middle middle_mem tail tail_boundaries
    prefix_outcomes tail_outcomes :
  sail_macro_schedule handle admissible s mem prefix prefix_boundaries middle middle_mem ->
  sail_schedule_outcomes handle s mem prefix prefix_boundaries prefix_outcomes ->
  sail_schedule_outcomes handle middle middle_mem tail tail_boundaries tail_outcomes ->
  sail_schedule_outcomes handle s mem (prefix ++ tail) (prefix_boundaries ++ tail_boundaries)
    (prefix_outcomes ++ tail_outcomes).
Proof.
  intros Hschedule. revert prefix_outcomes.
  induction Hschedule as [st m | st m i waiting si mi trace xs bs last mf Hadmit Hrun Hrest IH];
    intros expected Hprefix Htail; inversion Hprefix; subst; cbn.
  - exact Htail.
  - econstructor; [exact Hrun|eassumption|]. eapply IH; eassumption.
Qed.

Section SuffixOutcomes.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Notation handle := ScalarAccessBoardExactPmaMmioTraceReplay.handle.
Local Notation board_memory := ScalarAccessBoardExactPmaMmioTraceReplay.board_memory.
Local Notation replay := (scalar_exact_board_mmio_trace_schedule initial_ram disk sectors).
Local Notation outcomes := (map (fun round => macro_boundary_outcome (fst round))).

Theorem scalar_exact_board_mmio_suffix_outcomes_are_exact
    admissible sys h s prefix_inputs tail_inputs prefix_boundaries tail_boundaries
    prefix_observations tail_observations sysf hf middle middle_mem expected_prefix expected_tail :
  replay sys h s (prefix_inputs ++ tail_inputs) (prefix_boundaries ++ tail_boundaries)
    (prefix_observations ++ tail_observations) sysf hf ->
  length prefix_observations = length prefix_inputs ->
  sail_macro_schedule handle admissible s (board_memory sys)
    prefix_inputs prefix_boundaries middle middle_mem ->
  sail_schedule_outcomes handle s (board_memory sys) prefix_inputs prefix_boundaries expected_prefix ->
  sail_schedule_outcomes handle middle middle_mem tail_inputs tail_boundaries expected_tail ->
  outcomes tail_observations = expected_tail.
Proof.
  intros Hreplay Hobs Hschedule Hprefix Htail.
  assert (Hboundaries : length prefix_boundaries = length prefix_inputs).
  { clear - Hschedule.
    induction Hschedule as [st m | st m i waiting si mi trace xs bs last mf Hadmit Hrun Hrest IH].
    - reflexivity.
    - cbn. now rewrite IH. }
  pose proof (scalar_exact_board_mmio_prefix_outcomes_are_exact initial_ram disk sectors
    sys h s prefix_inputs tail_inputs prefix_boundaries tail_boundaries
    prefix_observations tail_observations sysf hf expected_prefix Hreplay Hboundaries Hobs Hprefix) as Hfirst.
  pose proof (scalar_exact_board_mmio_trace_schedule_projects_outcomes initial_ram disk sectors
    sys h s (prefix_inputs ++ tail_inputs) (prefix_boundaries ++ tail_boundaries)
    (prefix_observations ++ tail_observations) sysf hf Hreplay) as Hactual.
  pose proof (sail_schedule_outcomes_append_at_endpoint handle admissible s (board_memory sys)
    prefix_inputs prefix_boundaries middle middle_mem tail_inputs tail_boundaries
    expected_prefix expected_tail Hschedule Hprefix Htail) as Hexpected.
  pose proof (sail_schedule_outcomes_unique handle s (board_memory sys)
    (prefix_inputs ++ tail_inputs) (prefix_boundaries ++ tail_boundaries) _ _ Hactual Hexpected) as Hlabels.
  rewrite map_app, Hfirst in Hlabels.
  now apply app_inv_head in Hlabels.
Qed.
End SuffixOutcomes.
