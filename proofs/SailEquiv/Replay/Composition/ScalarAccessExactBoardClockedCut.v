(** * Relate both sides of any cut in a covered clocked Sail schedule *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule ScheduledOutcomeUniqueness MacroScheduleTwoWayReplay
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardExactPmaClockedSourceSchedule
  ScalarAccessBoardExactPmaSourceLabelledPrefixSafety ScalarAccessBoardExactPmaPrefixCertificate.

Open Scope Z_scope.

Section ClockedCut.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).
Local Notation handle := (sail_scalar_physical_effects board).
Local Notation clocked := (scalar_exact_board_clocked_replay_input initial_ram disk sectors).

Theorem scalar_exact_board_clocked_source_at_schedule_cut covered
    s mem inputs rounds sf mf labels sys h n :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors covered ->
  sail_macro_schedule handle (clocked covered) s mem inputs rounds sf mf ->
  sail_schedule_outcomes handle s mem inputs rounds labels ->
  boundary (sys, h) s mem ->
  let '(sp, mp) := sail_prefix_endpoint n s mem rounds in
  exists sysp hp sysf hf,
    source_outcome_schedule scalar_exact_board_clocked_source_step
      (sys, h) (firstn n inputs) (firstn n labels) (sysp, hp) /\
    boundary (sysp, hp) sp mp /\
    source_outcome_schedule scalar_exact_board_clocked_source_step
      (sysp, hp) (skipn n inputs) (skipn n labels) (sysf, hf) /\
    boundary (sysf, hf) sf mf.
Proof.
  intros Hmatch Hschedule Hlabels Hboundary.
  pose proof (sail_macro_schedule_split_at_prefix_endpoint handle (clocked covered)
    s mem inputs rounds sf mf labels n Hschedule Hlabels) as Hcut.
  destruct (sail_prefix_endpoint n s mem rounds) as [sp mp].
  destruct Hcut as (Hfirst & Hfirst_labels & Hrest & Hrest_labels).
  destruct (scalar_exact_board_match_clocked_source_schedule initial_ram disk sectors covered
    s mem _ _ sp mp _ sys h Hmatch Hfirst Hfirst_labels Hboundary)
    as (sysp & hp & Hpre & Hmiddle).
  destruct (scalar_exact_board_match_clocked_source_schedule initial_ram disk sectors covered
    sp mp _ _ sf mf _ sysp hp Hmatch Hrest Hrest_labels Hmiddle)
    as (sysf & hf & Hpost & Hfinal).
  exists sysp, hp, sysf, hf. exact (conj Hpre (conj Hmiddle (conj Hpost Hfinal))).
Qed.

End ClockedCut.
