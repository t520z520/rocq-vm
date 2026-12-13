(** * Add actual translated range loads to the board and TOR register schedule *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness MacroScheduleTwoWayReplay DirectRelaxedBoard
  ScalarAccessBoardExactPmaClockedSourceSchedule ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessExactBoardPmpTorFetchOnlyPhases ScalarAccessExactBoardRegisterReplayBeforeInstruction
  ScalarAccessExactBoardRegisterInput ScalarAccessExactBoardRegisterReplay
  ScalarAccessExactBoardRelaxedTraceReplay
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighSigReplay
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighClintFaultReplay
  ScalarAccessBoardExactPmaTranslatedTwoMemoryRangesReplayWidth.

Open Scope Z_scope.

Section RegisterTranslatedLoad.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).

Definition scalar_exact_board_register_translated_load_admissible i s mem :=
  scalar_exact_board_register_board_before_instruction_admissible initial_ram disk sectors
    scalar_exact_board_tor_fetch_only_input i s mem \/
  scalar_exact_board_translated_two_memory_ranges_width_input initial_ram disk sectors i s mem \/
  scalar_exact_board_translated_memory_low_high_sig_input initial_ram disk sectors i s mem \/
  scalar_exact_board_translated_memory_low_high_clint_fault_input initial_ram disk sectors i s mem.

Definition scalar_exact_board_register_translated_load_replay_case i s mem :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  scalar_exact_board_register_translated_load_admissible
    (scalar_exact_board_register_input s (input_step_no i)) s mem.

Lemma scalar_exact_board_register_translated_load_matcher :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    scalar_exact_board_register_translated_load_admissible.
Proof.
  unfold scalar_exact_board_register_translated_load_admissible.
  apply scalar_exact_board_source_labelled_matcher_union.
  - apply scalar_exact_board_register_board_before_instruction_tor_matcher.
  - apply scalar_exact_board_source_labelled_matcher_union.
    + apply scalar_exact_board_translated_two_memory_ranges_width_source_matcher.
    + apply scalar_exact_board_source_labelled_matcher_union.
      * apply scalar_exact_board_translated_memory_low_high_sig_source_matcher.
      * apply scalar_exact_board_translated_memory_low_high_clint_fault_source_matcher.
Qed.

Theorem scalar_exact_board_schedule_replays_register_inputs_with_translated_loads
    s mem inputs rounds sf mf sys h :
  sail_macro_schedule handle scalar_exact_board_register_translated_load_replay_case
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
  apply scalar_exact_board_schedule_replays_register_inputs.
  apply scalar_exact_board_register_translated_load_matcher.
Qed.
End RegisterTranslatedLoad.
