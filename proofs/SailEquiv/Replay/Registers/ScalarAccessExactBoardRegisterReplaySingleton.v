(** * Replay a single actual before-instruction phase with an exact outcome *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness BoundaryOutcomeAgreement
  MacroScheduleTwoWayReplay ScalarAccessBoardExactPmaClockedSourceSchedule
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessExactBoardRegisterInput
  ScalarAccessExactBoardRegisterReplay ScalarAccessExactBoardRegisterReplayBeforeInstruction
  ScalarAccessExactBoardRelaxedTraceReplay.

Import ListNotations.
Open Scope Z_scope.

Section RegisterReplaySingleton.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).
Local Definition admission phase :=
  (scalar_exact_board_register_board_before_instruction_admissible initial_ram disk sectors phase).

Theorem scalar_exact_board_register_replay_singleton_before_instruction
    phase sys h i s mem waiting final final_mem trace label :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors (admission phase) ->
  boundary (sys, h) s mem ->
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  phase (scalar_exact_board_register_input s (input_step_no i)) s mem ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
    s mem waiting trace label ->
  exists canonical sysf hf observations,
    map (fun round => macro_boundary_outcome (fst round)) observations = [label] /\
    Forall2 scalar_board_run_inputs_agree canonical [i] /\
    scalar_exact_board_relaxed_trace_schedule sys h observations sysf hf /\
    source_outcome_schedule scalar_exact_board_clocked_source_step (sys, h)
      canonical [label] (sysf, hf) /\
    boundary (sysf, hf) final final_mem.
Proof.
  intros Hmatch Hinitial Hexit Htick Hphase Hrun Hlabel.
  set (rounds := [(waiting, final, final_mem, trace)]).
  assert (Hregister : sail_macro_schedule handle
    (fun j r m => input_exit_wait j = false /\ input_tick j = (fun _ => true) /\
      admission phase (scalar_exact_board_register_input r (input_step_no j)) r m)
    s mem [i] rounds final final_mem).
  { econstructor; [|exact Hrun|constructor].
    split; [exact Hexit|]. split; [exact Htick|].
    right. split; [reflexivity|]. split; [intro stalled; reflexivity|].
    intros sysh hh w final' final_mem' trace' execution info Hmem Hboundary Hactual Hobs.
    exact Hphase. }
  destruct (scalar_exact_board_schedule_replays_register_inputs initial_ram disk sectors
    (admission phase) s mem [i] rounds final final_mem sys h Hmatch Hregister Hinitial)
    as (canonical & sysf & hf & observations & Hinputs & Hrelaxed & Hsource & Hlabels & Hfinal & _).
  assert (Hexpected : sail_schedule_outcomes handle s mem [i] rounds [label]).
  { econstructor; [exact Hrun|exact Hlabel|constructor]. }
  pose proof (sail_schedule_outcomes_unique handle s mem [i] rounds _ _
    Hlabels Hexpected) as Hsame.
  exists canonical, sysf, hf, observations.
  split; [exact Hsame|]. split; [exact Hinputs|]. split; [exact Hrelaxed|].
  split; [rewrite <- Hsame; exact Hsource|exact Hfinal].
Qed.
End RegisterReplaySingleton.
