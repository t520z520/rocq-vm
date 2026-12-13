(** * Admit fully framed raw traps in the computed mixed reset replay *)
From Stdlib Require Import ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaRawRamOutcomeSchedule
  ScalarAccessBoardExactPmaRawStoreProtectionOutcomeSchedule
  ScalarAccessBoardExactPmaRawSplitStoreProtectionOutcomeSchedule
  ScalarAccessBoardExactPmaRawDataTrapOutcomeSchedule
  ScalarAccessBoardExactPmaRawServedDataTrapOutcomeSchedule
  ScalarAccessBoardExactPmaRawDecodedDataTrapOutcomeSchedule
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaMixedRawTrapRoutesReplay
  ScalarAccessBoardExactPmaMixedComputedDataTrapReplay
  ScalarAccessBoardExactPmaRawBareAlignedLoadTrapControls.

Section MixedComputedFramedTraps.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Theorem scalar_exact_board_mixed_computed_data_trap_admits_framed i s mem :
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem ->
  scalar_exact_board_mixed_computed_data_trap_admissible initial_ram disk sectors i s mem.
Proof.
  intro Hframed.
  left. left.
  unfold scalar_exact_board_mixed_raw_data_trap_admissible.
  right. left.
  unfold scalar_exact_board_ram_outcome_schedule_with_raw_data_traps_input.
  left.
  unfold scalar_exact_board_ram_outcome_schedule_with_served_data_traps_input.
  left.
  unfold scalar_exact_board_ram_outcome_schedule_with_data_trap_input.
  left.
  unfold scalar_exact_board_ram_outcome_schedule_with_split_store_protection_input.
  left.
  unfold scalar_exact_board_ram_outcome_schedule_with_store_protection_input.
  left.
  unfold scalar_exact_board_raw_ram_outcome_schedule_input.
  now right.
Qed.

Theorem scalar_exact_board_mixed_computed_data_trap_admits_raw_bare_aligned_load i s mem :
  scalar_exact_board_observed_raw_bare_aligned_load_trap_with_controls_input
    initial_ram disk sectors i s mem ->
  scalar_exact_board_mixed_computed_data_trap_admissible initial_ram disk sectors i s mem.
Proof.
  intro Hload.
  apply scalar_exact_board_mixed_computed_data_trap_admits_framed.
  now apply scalar_exact_board_observed_raw_bare_aligned_load_trap_with_controls_is_framed.
Qed.

End MixedComputedFramedTraps.
