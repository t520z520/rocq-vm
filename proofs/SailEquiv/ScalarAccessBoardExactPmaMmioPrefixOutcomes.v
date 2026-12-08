(** * Architectural outcomes of a finite prefix of an ordered MMIO schedule *)
From Stdlib Require Import List PeanoNat ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM Interface.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaObservedFetchOnlyMatchers ScalarAccessBoardExactPmaFetchOnlyPrefixReplay.

Import ListNotations.

Section PrefixOutcomes.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Notation handle := ScalarAccessBoardExactPmaMmioTraceReplay.handle.
Local Notation board_memory := ScalarAccessBoardExactPmaMmioTraceReplay.board_memory.
Local Notation boundary := (scalar_exact_board_machine_pmm_boundary initial_ram disk sectors).
Local Notation replay := (scalar_exact_board_mmio_trace_schedule initial_ram disk sectors).

Lemma scalar_exact_board_mmio_trace_schedule_firstn sys h s
    inputs boundaries observations sysf hf :
  replay sys h s inputs boundaries observations sysf hf ->
  forall n, exists sys_prefix h_prefix,
    replay sys h s (firstn n inputs) (firstn n boundaries) (firstn n observations)
      sys_prefix h_prefix.
Proof.
  induction 1 as [sys h s | sys h s i waiting sys1 h1 s1 trace observation
    inputs boundaries observations sysf hf Hrun Hround Hrest IH].
  - intros [|n]; exists sys, h; constructor.
  - intros [|n].
    + exists sys, h. constructor.
    + destruct (IH n) as (sys_prefix & h_prefix & Hprefix).
      exists sys_prefix, h_prefix. cbn [firstn].
      econstructor; [exact Hrun|exact Hround|exact Hprefix].
Qed.

Theorem scalar_exact_board_mmio_prefix_outcomes_are_exact
    sys h s prefix_inputs tail_inputs prefix_boundaries tail_boundaries
    prefix_observations tail_observations sysf hf expected :
  replay sys h s (prefix_inputs ++ tail_inputs) (prefix_boundaries ++ tail_boundaries)
    (prefix_observations ++ tail_observations) sysf hf ->
  length prefix_boundaries = length prefix_inputs ->
  length prefix_observations = length prefix_inputs ->
  sail_schedule_outcomes handle s (board_memory sys) prefix_inputs prefix_boundaries expected ->
  map (fun round => macro_boundary_outcome (fst round)) prefix_observations = expected.
Proof.
  intros Hreplay Hboundaries Hobservations Hexpected.
  destruct (scalar_exact_board_mmio_trace_schedule_firstn _ _ _ _ _ _ _ _ Hreplay
    (length prefix_inputs)) as (sys_prefix & h_prefix & Hprefix).
  assert (Hfirstn : forall (A : Type) (prefix tail : list A) n,
      length prefix = n -> firstn n (prefix ++ tail) = prefix).
  { intros A pref tail n <-.
    rewrite firstn_app, firstn_all, Nat.sub_diag. cbn. now rewrite app_nil_r. }
  rewrite (Hfirstn _ prefix_inputs tail_inputs _ eq_refl),
    (Hfirstn _ prefix_boundaries tail_boundaries _ Hboundaries),
    (Hfirstn _ prefix_observations tail_observations _ Hobservations) in Hprefix.
  pose proof (scalar_exact_board_mmio_trace_schedule_projects_outcomes initial_ram disk sectors
    sys h s prefix_inputs prefix_boundaries prefix_observations sys_prefix h_prefix Hprefix)
    as Hactual.
  exact (sail_schedule_outcomes_unique handle s (board_memory sys) prefix_inputs prefix_boundaries
    _ _ Hactual Hexpected).
Qed.

Theorem scalar_exact_board_replay_fetch_only_prefix_with_exact_outcomes
    fetch_only suffix sys h s prefix prefix_boundaries middle middle_mem
    tail tail_boundaries sf memf expected :
  scalar_exact_board_fetch_only_outcome_matcher initial_ram disk sectors fetch_only ->
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors suffix ->
  sail_macro_schedule handle fetch_only s (board_memory sys)
    prefix prefix_boundaries middle middle_mem ->
  sail_macro_schedule handle suffix middle middle_mem tail tail_boundaries sf memf ->
  sail_schedule_outcomes handle s (board_memory sys) prefix prefix_boundaries expected ->
  boundary sys h s ->
  exists sysf hf prefix_observations tail_observations,
    replay sys h s (prefix ++ tail) (prefix_boundaries ++ tail_boundaries)
      (prefix_observations ++ tail_observations) sysf hf /\
    map (fun round => macro_boundary_outcome (fst round)) prefix_observations = expected /\
    Forall (fun rnd => snd rnd = []) prefix_observations /\
    boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros Hfetch Hsuffix Hprefix Htail Hexpected Hboundary.
  destruct (scalar_exact_board_replay_fetch_only_prefix_with_mixed_suffix initial_ram disk sectors
    fetch_only suffix s (board_memory sys) prefix prefix_boundaries middle middle_mem
    Hfetch Hsuffix Hprefix tail tail_boundaries sf memf Htail sys h eq_refl Hboundary)
    as (sysf & hf & pre & post & Hreplay & Hlength & Hall & Hfinal).
  assert (Hboundaries : length prefix_boundaries = length prefix).
  { clear - Hprefix.
    induction Hprefix as [st mem | st mem i waiting si mi trace xs bs last mf Hadmit Hrun Hrest IH].
    - reflexivity.
    - cbn. now rewrite IH. }
  exists sysf, hf, pre, post.
  split; [exact Hreplay|]. split; [|exact (conj Hall Hfinal)].
  exact (scalar_exact_board_mmio_prefix_outcomes_are_exact
    sys h s prefix tail prefix_boundaries tail_boundaries pre post sysf hf expected
    Hreplay Hboundaries Hlength Hexpected).
Qed.
End PrefixOutcomes.
