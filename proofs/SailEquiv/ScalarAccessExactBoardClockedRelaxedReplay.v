(** * Relate a covered Sail run to relaxed replay with the same boundary observations *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness MacroScheduleTwoWayReplay
  DirectRelaxedBoard ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaClockedSourceSchedule ScalarAccessExactBoardClockedReplay
  ScalarAccessExactBoardRelaxedTraceReplay.

Open Scope Z_scope.

Section ClockedRelaxedReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).
Local Notation handle := (sail_scalar_physical_effects board).

Theorem scalar_exact_board_sail_schedule_in_relaxed_trace covered
    s mem inputs rounds sf mf sys h :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors covered ->
  sail_macro_schedule handle
    (scalar_exact_board_clocked_replay_input initial_ram disk sectors covered)
    s mem inputs rounds sf mf ->
  boundary (sys, h) s mem ->
  exists sysf hf observations,
    let labels := map (fun round => macro_boundary_outcome (fst round)) observations in
    scalar_exact_board_relaxed_trace_schedule sys h observations sysf hf /\
    source_outcome_schedule scalar_exact_board_clocked_source_step (sys, h)
      inputs labels (sysf, hf) /\
    sail_schedule_outcomes handle s mem inputs rounds labels /\
    boundary (sysf, hf) sf mf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf.
Proof.
  intros Hmatch Hrun Hstart.
  destruct (scalar_exact_board_clocked_replay_with_observations initial_ram disk sectors
    covered s mem inputs rounds sf mf Hmatch Hrun sys h Hstart)
    as (sysf & hf & observations & Hsource & Hclocked & Hlabels & Hfinal & Hrelaxed).
  exists sysf, hf, observations.
  split; [now apply scalar_exact_board_source_schedule_has_relaxed_trace|].
  exact (conj Hclocked (conj Hlabels (conj Hfinal Hrelaxed))).
Qed.
End ClockedRelaxedReplay.
