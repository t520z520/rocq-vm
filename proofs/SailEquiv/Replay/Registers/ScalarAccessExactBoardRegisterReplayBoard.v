(** * Register-sampled replay for extended instruction, trap, RAM and MMIO cases *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness MacroScheduleTwoWayReplay DirectRelaxedBoard
  ScalarAccessBoardExactPmaClockedSourceSchedule ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaObservedFenceModes ScalarAccessBoardExactPmaBaseAluSchedule
  ScalarAccessBoardExactPmaObservedRawRamOutcomeReplay ScalarAccessBoardExactPmaBeforeInstructionReplay
  ScalarAccessBoardExactPmaLabelledBeforeInstruction ScalarAccessBoardExactPmaLabelledExtendedReplay
  ScalarAccessBoardExactPmaLabelledMemoryCsrReplay ScalarAccessExactBoardRamSourceMatcher
  ScalarAccessExactBoardDataSourceMatcher
  ScalarAccessExactBoardRegisterReplayMmio ScalarAccessExactBoardRegisterReplay
  ScalarAccessExactBoardRegisterInput ScalarAccessExactBoardRelaxedTraceReplay.

Open Scope Z_scope.

Section RegisterReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).
Local Definition active i s mem :=
  scalar_exact_board_labelled_extended_active_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_fence_modes_input i s mem \/
  scalar_exact_board_observed_base_alu_input i s mem \/
  scalar_exact_board_observed_raw_ram_outcome_admissible initial_ram disk sectors i s mem.

Definition scalar_exact_board_register_board_admissible i s mem :=
  scalar_exact_board_register_mmio_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_before_instruction_admissible_for initial_ram disk sectors active i s mem \/
  scalar_exact_board_labelled_memory_csr_input initial_ram disk sectors i s mem.

Definition scalar_exact_board_register_board_replay_case i s mem :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  scalar_exact_board_register_board_admissible
    (scalar_exact_board_register_input s (input_step_no i)) s mem.

Lemma scalar_exact_board_register_board_matcher :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    scalar_exact_board_register_board_admissible.
Proof.
  unfold scalar_exact_board_register_board_admissible.
  apply scalar_exact_board_source_labelled_matcher_union.
  - apply scalar_exact_board_register_mmio_matcher.
  - apply scalar_exact_board_source_labelled_matcher_union.
    + apply scalar_exact_board_source_labelled_matcher_from_ram.
      apply scalar_exact_board_labelled_before_instruction_matcher.
      intros i sys h s waiting final final_mem trace Hinvariant Hpmm
        [Hextended | [Hfence | [Halu | Hram]]] Hactual.
      * exact (scalar_exact_board_labelled_extended_active_matcher initial_ram disk sectors
          i sys h s waiting final final_mem trace Hinvariant Hpmm Hextended Hactual).
      * exact (scalar_exact_board_observed_fence_modes_ram_outcome_matcher initial_ram disk sectors
          i sys h s waiting final final_mem trace Hinvariant Hpmm Hfence Hactual).
      * exact (scalar_exact_board_observed_base_alu_outcome_matcher initial_ram disk sectors
          i sys h s waiting final final_mem trace Hinvariant Hpmm Halu Hactual).
      * exact (scalar_exact_board_observed_raw_ram_outcome_matcher initial_ram disk sectors
          i sys h s waiting final final_mem trace Hinvariant Hpmm Hram Hactual).
    + apply scalar_exact_board_source_labelled_matcher_from_data.
      apply scalar_exact_board_labelled_memory_csr_matcher.
Qed.

Theorem scalar_exact_board_schedule_replays_register_inputs_with_board_cases
    s mem inputs rounds sf mf sys h :
  sail_macro_schedule handle scalar_exact_board_register_board_replay_case s mem inputs rounds sf mf ->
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
  apply scalar_exact_board_register_board_matcher.
Qed.
End RegisterReplay.
