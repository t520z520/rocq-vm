(** * Replay a covered register-sampled schedule with its supplied Sail labels *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness MacroScheduleTwoWayReplay
  ScalarAccessBoardExactPmaClockedSourceSchedule
  ScalarAccessExactBoardRegisterInput ScalarAccessExactBoardRegisterReplayBoard
  ScalarAccessExactBoardRelaxedTraceReplay ScalarAccessExactBoardClockedRelaxedReplay.

Open Scope Z_scope.

Section RegisterReplayKnownLabels.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition handle := sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000).
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).

Theorem scalar_exact_board_register_board_replays_known_outcomes
    s mem inputs rounds sf mf labels sys h :
  sail_macro_schedule handle
    (scalar_exact_board_register_board_replay_case initial_ram disk sectors)
    s mem inputs rounds sf mf ->
  sail_schedule_outcomes handle s mem inputs rounds labels ->
  boundary (sys, h) s mem ->
  let canonical := scalar_exact_board_sample_schedule s inputs rounds in
  exists sysf hf observations,
    scalar_exact_board_relaxed_trace_schedule sys h observations sysf hf /\
    map (fun round => macro_boundary_outcome (fst round)) observations = labels /\
    source_outcome_schedule scalar_exact_board_clocked_source_step (sys, h)
      canonical labels (sysf, hf) /\
    boundary (sysf, hf) sf mf.
Proof.
  intros Hrun Hlabels Hstart canonical.
  destruct (scalar_exact_board_sample_schedule_correct initial_ram disk sectors
    (scalar_exact_board_register_board_admissible initial_ram disk sectors)
    s mem inputs rounds sf mf Hrun) as (Hinputs & Hclocked).
  change (Forall2 scalar_board_run_inputs_agree canonical inputs) in Hinputs.
  change (sail_macro_schedule handle
    (scalar_exact_board_clocked_replay_input initial_ram disk sectors
      (scalar_exact_board_register_board_admissible initial_ram disk sectors))
    s mem canonical rounds sf mf) in Hclocked.
  destruct (scalar_exact_board_sail_schedule_in_relaxed_trace initial_ram disk sectors
    _ s mem canonical rounds sf mf sys h
    (scalar_exact_board_register_board_matcher initial_ram disk sectors) Hclocked Hstart)
    as (sysf & hf & observations & Htrace & Hsource & Hobserved & Hfinal & _).
  pose proof (sail_schedule_outcomes_with_agreeing_run_inputs handle
    s mem canonical rounds _ inputs Hobserved Hinputs) as Hactual.
  assert (Hequal : map (fun round => macro_boundary_outcome (fst round)) observations = labels).
  { eapply sail_schedule_outcomes_unique; eassumption. }
  exists sysf, hf, observations.
  split; [exact Htrace|]. split; [exact Hequal|].
  split; [now rewrite <- Hequal|exact Hfinal].
Qed.
End RegisterReplayKnownLabels.
