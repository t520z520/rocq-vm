(** * Clock-aligned source replay for the certified board case family *)
From Stdlib Require Import ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule ScheduledOutcomeUniqueness MacroScheduleTwoWayReplay
  ScalarAccessBoardExactPmaClockedSourceSchedule ScalarAccessExactBoardSourceReplayCases
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaTranslatedTwoMemoryRangesReplay.

Open Scope Z_scope.

Section ClockedCases.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition handle :=
  sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000).
Local Definition covered i s mem :=
  (exists case, scalar_exact_board_replay_case_input initial_ram disk sectors case i s mem) \/
  scalar_exact_board_translated_two_memory_ranges_input initial_ram disk sectors i s mem.
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).

Theorem scalar_exact_board_clocked_source_schedule_for_cases
    s mem inputs rounds sf mf labels sys h :
  sail_macro_schedule handle
    (scalar_exact_board_clocked_replay_input initial_ram disk sectors covered)
    s mem inputs rounds sf mf ->
  sail_schedule_outcomes handle s mem inputs rounds labels ->
  boundary (sys, h) s mem ->
  exists sysf hf,
    source_outcome_schedule scalar_exact_board_clocked_source_step (sys, h) inputs labels (sysf, hf) /\
    boundary (sysf, hf) sf mf.
Proof.
  intros Hschedule Hlabels Hboundary.
  eapply scalar_exact_board_match_clocked_source_schedule; [|exact Hschedule|exact Hlabels|exact Hboundary].
  apply scalar_exact_board_source_labelled_matcher_union.
  - apply scalar_exact_board_source_matcher_for_replay_cases.
  - apply scalar_exact_board_translated_two_memory_ranges_source_matcher.
Qed.
End ClockedCases.
