(** * Replay both segments at a concrete Sail boundary using relaxed steps *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness MacroScheduleTwoWayReplay
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardExactPmaClockedSourceSchedule
  ScalarAccessBoardExactPmaSourceLabelledPrefixSafety ScalarAccessBoardExactPmaPrefixCertificate
  ScalarAccessExactBoardRelaxedTraceReplay ScalarAccessExactBoardClockedRelaxedReplay.

Open Scope Z_scope.

Section ClockedRelaxedCut.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition handle := sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000).
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).
Local Notation clocked := (scalar_exact_board_clocked_replay_input initial_ram disk sectors).
Local Definition observation_labels : list (HartMacroObservation * list BusTxn) -> list HartOutcome :=
  map (fun round => macro_boundary_outcome (fst round)).

Theorem scalar_exact_board_clocked_relaxed_at_schedule_cut covered
    s mem inputs rounds sf mf sys h n :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors covered ->
  sail_macro_schedule handle (clocked covered) s mem inputs rounds sf mf ->
  boundary (sys, h) s mem ->
  let '(sp, mp) := sail_prefix_endpoint n s mem rounds in
  exists sysp hp sysf hf before after,
    scalar_exact_board_relaxed_trace_schedule sys h before sysp hp /\
    source_outcome_schedule scalar_exact_board_clocked_source_step (sys, h)
      (firstn n inputs) (observation_labels before) (sysp, hp) /\
    boundary (sysp, hp) sp mp /\
    scalar_exact_board_relaxed_trace_schedule sysp hp after sysf hf /\
    source_outcome_schedule scalar_exact_board_clocked_source_step (sysp, hp)
      (skipn n inputs) (observation_labels after) (sysf, hf) /\
    boundary (sysf, hf) sf mf /\
    sail_schedule_outcomes handle s mem inputs rounds
      (observation_labels before ++ observation_labels after).
Proof.
  intros Hmatch Hrun Hstart.
  destruct (scalar_exact_board_sail_schedule_in_relaxed_trace initial_ram disk sectors
    covered s mem inputs rounds sf mf sys h Hmatch Hrun Hstart)
    as (_ & _ & observations & _ & _ & Hlabels & _).
  pose proof (sail_macro_schedule_split_at_prefix_endpoint handle (clocked covered)
    s mem inputs rounds sf mf _ n Hrun Hlabels) as Hcut.
  destruct (sail_prefix_endpoint n s mem rounds) as [sp mp].
  destruct Hcut as (Hfirst & Hfirst_labels & Hrest & Hrest_labels).
  destruct (scalar_exact_board_sail_schedule_in_relaxed_trace initial_ram disk sectors
    covered s mem _ _ sp mp sys h Hmatch Hfirst Hstart)
    as (sysp & hp & before & Hpre & Hpre_clock & Hpre_labels & Hmiddle & _).
  destruct (scalar_exact_board_sail_schedule_in_relaxed_trace initial_ram disk sectors
    covered sp mp _ _ sf mf sysp hp Hmatch Hrest Hmiddle)
    as (sysf & hf & after & Hpost & Hpost_clock & Hpost_labels & Hfinal & _).
  assert (Hlabel_pre : observation_labels before = firstn n (observation_labels observations)).
  { eapply sail_schedule_outcomes_unique; [exact Hpre_labels|exact Hfirst_labels]. }
  assert (Hlabel_post : observation_labels after = skipn n (observation_labels observations)).
  { eapply sail_schedule_outcomes_unique; [exact Hpost_labels|exact Hrest_labels]. }
  exists sysp, hp, sysf, hf, before, after.
  split; [exact Hpre|]. split; [exact Hpre_clock|]. split; [exact Hmiddle|].
  split; [exact Hpost|]. split; [exact Hpost_clock|]. split; [exact Hfinal|].
  rewrite Hlabel_pre, Hlabel_post, firstn_skipn. exact Hlabels.
Qed.
End ClockedRelaxedCut.
