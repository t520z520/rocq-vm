(** * Add RAM instruction matchers to register-sampled board replay *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness MacroScheduleTwoWayReplay DirectRelaxedBoard
  ScalarAccessBoardExactPmaClockedSourceSchedule ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaBeforeInstructionReplay
  ScalarAccessBoardExactPmaLabelledBeforeInstruction ScalarAccessExactBoardRamSourceMatcher
  ScalarAccessExactBoardRegisterReplay ScalarAccessExactBoardRegisterReplayBoard
  ScalarAccessExactBoardRegisterInput ScalarAccessExactBoardRelaxedTraceReplay
  ScalarAccessExactBoardPmpTorFetchOnlyPhases.

Open Scope Z_scope.

Section RegisterBoardWithRam.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).

Definition scalar_exact_board_register_board_before_instruction_admissible active i s mem :=
  scalar_exact_board_register_board_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_before_instruction_admissible_for initial_ram disk sectors active i s mem.

Definition scalar_exact_board_register_board_before_instruction_replay_case active i s mem :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  scalar_exact_board_register_board_before_instruction_admissible active
    (scalar_exact_board_register_input s (input_step_no i)) s mem.

Theorem scalar_exact_board_register_board_before_instruction_matcher active :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors active ->
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_register_board_before_instruction_admissible active).
Proof.
  intro Hactive.
  unfold scalar_exact_board_register_board_before_instruction_admissible.
  apply scalar_exact_board_source_labelled_matcher_union.
  - apply scalar_exact_board_register_board_matcher.
  - apply scalar_exact_board_source_labelled_matcher_from_ram.
    exact (scalar_exact_board_labelled_before_instruction_matcher
      initial_ram disk sectors active Hactive).
Qed.

Theorem scalar_exact_board_schedule_replays_register_inputs_with_ram_instructions
    active s mem inputs rounds sf mf sys h :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors active ->
  sail_macro_schedule handle (scalar_exact_board_register_board_before_instruction_replay_case active)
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
  intro Hactive.
  apply scalar_exact_board_schedule_replays_register_inputs.
  exact (scalar_exact_board_register_board_before_instruction_matcher active Hactive).
Qed.

Corollary scalar_exact_board_register_board_before_instruction_tor_matcher :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_register_board_before_instruction_admissible scalar_exact_board_tor_fetch_only_input).
Proof.
  apply scalar_exact_board_register_board_before_instruction_matcher.
  intros i sys h s waiting sf mf trace Hboundary Hpmm Hadmit Hrun.
  destruct (scalar_exact_board_tor_fetch_only_matcher initial_ram disk sectors
    i sys h s waiting sf mf trace Hboundary Hpmm Hadmit Hrun)
    as (sysf & hf & observation & Hmem & Hround & _).
  exists sysf, hf, observation. exact (conj Hmem Hround).
Qed.
End RegisterBoardWithRam.
