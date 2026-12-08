(** * Transfer a relaxed invariant to the labels of each covered Sail round *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardExactPmaClockedSourceSchedule
  ScalarAccessExactBoardRelaxedTraceReplay ScalarAccessExactBoardClockedRelaxedReplay.

Open Scope Z_scope.

Section ClockedRelaxedSafety.
Context `{FloatOps}.
Context (invariant : SysState -> HartState -> Prop).
Context (safe : HartMacroObservation -> Prop).
Hypothesis relaxed_round_safe : forall sys h obs middle hm,
  invariant sys h ->
  scalar_exact_board_relaxed_trace_round sys h obs middle hm ->
  invariant middle hm /\ safe obs.

Local Lemma relaxed_schedule_safe sys h observations sysf hf :
  scalar_exact_board_relaxed_trace_schedule sys h observations sysf hf ->
  invariant sys h ->
  invariant sysf hf /\ Forall (fun round => safe (fst round)) observations.
Proof.
  induction 1 as [sys h | sys h obs middle hm tail sysf hf Hstep Htail IH];
    intro Hinv.
  - split; [exact Hinv|constructor].
  - destruct (relaxed_round_safe _ _ _ _ _ Hinv Hstep) as (Hmiddle & Hsafe).
    destruct (IH Hmiddle) as (Hfinal & Hrest).
    split; [exact Hfinal|now constructor].
Qed.

Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).
Local Notation handle := (sail_scalar_physical_effects board).

Theorem scalar_exact_board_clocked_relaxed_invariant_transfer covered
    s mem inputs rounds sf mf sys h (safe_label : HartOutcome -> Prop) :
  (forall obs, safe obs -> safe_label (macro_boundary_outcome obs)) ->
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors covered ->
  sail_macro_schedule handle
    (scalar_exact_board_clocked_replay_input initial_ram disk sectors covered)
    s mem inputs rounds sf mf ->
  boundary (sys, h) s mem ->
  invariant sys h ->
  exists sysf hf observations labels,
    scalar_exact_board_relaxed_trace_schedule sys h observations sysf hf /\
    Forall (fun round => safe (fst round)) observations /\
    sail_schedule_outcomes handle s mem inputs rounds labels /\
    Forall safe_label labels /\
    boundary (sysf, hf) sf mf /\ invariant sysf hf.
Proof.
  intros Hlabel_safe Hmatch Hrun Hstart Hinv.
  destruct (scalar_exact_board_sail_schedule_in_relaxed_trace initial_ram disk sectors
    covered s mem inputs rounds sf mf sys h Hmatch Hrun Hstart)
    as (sysf & hf & observations & Htrace & _ & Hlabels & Hfinal & _).
  destruct (relaxed_schedule_safe _ _ _ _ _ Htrace Hinv) as (Hinvf & Hsafe).
  exists sysf, hf, observations,
    (map (fun round => macro_boundary_outcome (fst round)) observations).
  assert (Hsafe_labels : Forall safe_label
    (map (fun round => macro_boundary_outcome (fst round)) observations)).
  { rewrite Forall_map. eapply Forall_impl; [exact Hsafe|].
    intros round Hobs. exact (Hlabel_safe (fst round) Hobs). }
  exact (conj Htrace (conj Hsafe (conj Hlabels (conj Hsafe_labels (conj Hfinal Hinvf))))).
Qed.
End ClockedRelaxedSafety.
