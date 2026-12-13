(** * Replay selected instruction and passive labels with exact timer transactions *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailMacro SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  SeqMacroOutcome ScheduledOutcomeUniqueness DirectRelaxedBoard
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaBeforeInstructionReplay
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaRawRamOutcomeSchedule
  ScalarAccessBoardExactPmaObservedIntegerControlReplay
  ScalarAccessBoardExactPmaObservedWfiEntry ScalarAccessBoardExactPmaObservedUserWfiTrap
  ScalarAccessBoardExactPmaObservedCompressedIllegal
  ScalarAccessBoardExactPmaRawCompressedStoreTranslationTrapSchedule
  ScalarAccessBoardExactPmaRawCompressedWordStoreTranslationTrapSchedule
  ScalarAccessBoardExactPmaLabelledBeforeInstruction ScalarAccessBoardExactPmaLabelledWfiInstruction
  ScalarAccessBoardExactPmaDataOutcomeSchedule.

Open Scope Z_scope.

Section ExactLabelledBoardReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Definition scalar_exact_board_labelled_active_input i s mem : Prop :=
  scalar_exact_board_observed_integer_control_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_wfi_entry_input i s mem \/
  scalar_exact_board_observed_user_wfi_trap_input i s mem \/
  scalar_exact_board_observed_compressed_illegal_input i s mem \/
  scalar_exact_board_observed_compressed_store_translation_trap_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_word_store_translation_trap_input initial_ram disk sectors i s mem.

Theorem scalar_exact_board_labelled_active_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors scalar_exact_board_labelled_active_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm
    [Hinteger | [Hentry | [Huser | [Hillegal | [Hsd | Hsw]]]]] Hrun.
  - exact (scalar_exact_board_observed_integer_control_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hinteger Hrun).
  - exact (scalar_exact_board_labelled_wfi_entry_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hentry Hrun).
  - exact (scalar_exact_board_labelled_user_wfi_trap_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Huser Hrun).
  - apply (scalar_exact_board_raw_ram_outcome_schedule_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm); [|exact Hrun].
    right. now apply scalar_exact_board_observed_compressed_illegal_is_framed.
  - exact (scalar_exact_board_observed_compressed_store_translation_trap_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hsd Hrun).
  - exact (scalar_exact_board_observed_compressed_word_store_translation_trap_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hsw Hrun).
Qed.

Definition scalar_exact_board_labelled_board_input :=
  scalar_exact_board_data_outcome_input initial_ram disk sectors
    (scalar_exact_board_before_instruction_admissible_for initial_ram disk sectors
      scalar_exact_board_labelled_active_input).

Theorem scalar_exact_board_replay_labelled_board_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_labelled_board_input
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_data_outcome_schedule initial_ram disk sectors sys0 h0 s0
      inputs boundaries observations sysf hf /\
    sail_schedule_outcomes handle s0 (board_memory sys0) inputs boundaries
      (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  destruct (scalar_exact_board_replay_data_outcome_schedule_from_reset initial_ram disk sectors
    (scalar_exact_board_before_instruction_admissible_for initial_ram disk sectors
      scalar_exact_board_labelled_active_input) inputs boundaries sf memf
    (scalar_exact_board_labelled_before_instruction_matcher initial_ram disk sectors
      scalar_exact_board_labelled_active_input scalar_exact_board_labelled_active_matcher)
    Hschedule) as (sysf & hf & observations & Hreplay & Hrelaxed & Hboundary & Hmemory).
  exists sysf, hf, observations. split; [exact Hreplay|]. split; [|exact (conj Hrelaxed (conj Hboundary Hmemory))].
  exact (scalar_exact_board_data_outcome_schedule_projects_outcomes initial_ram disk sectors
    sys0 h0 s0 inputs boundaries observations sysf hf Hreplay).
Qed.

End ExactLabelledBoardReplay.
