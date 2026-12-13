(** * Admit raw ordinary STORE traps in the exact and mixed replays *)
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
  ScalarAccessBoardExactPmaComputedRamOutcomeReplay
  ScalarAccessBoardExactPmaMixedComputedDataTrapReplay
  ScalarAccessBoardExactPmaMixedComputedFramedTraps
  ScalarAccessBoardExactPmaRawOrdinaryStoreTrap.

Section OrdinaryStoreTrapAdmissions.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Theorem scalar_exact_board_computed_ram_outcome_admits_framed i s mem :
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem ->
  scalar_exact_board_computed_ram_outcome_admissible initial_ram disk sectors i s mem.
Proof.
  intro Hframed.
  left.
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

Theorem scalar_exact_board_computed_ram_outcome_admits_raw_ordinary_store_trap i s mem :
  scalar_exact_board_observed_raw_ordinary_store_trap_input initial_ram disk sectors i s mem ->
  scalar_exact_board_computed_ram_outcome_admissible initial_ram disk sectors i s mem.
Proof.
  intro Hstore.
  apply scalar_exact_board_computed_ram_outcome_admits_framed.
  now apply scalar_exact_board_observed_raw_ordinary_store_trap_is_framed.
Qed.

Theorem scalar_exact_board_mixed_computed_data_trap_admits_raw_ordinary_store_trap i s mem :
  scalar_exact_board_observed_raw_ordinary_store_trap_input initial_ram disk sectors i s mem ->
  scalar_exact_board_mixed_computed_data_trap_admissible initial_ram disk sectors i s mem.
Proof.
  intro Hstore.
  apply scalar_exact_board_mixed_computed_data_trap_admits_framed.
  now apply scalar_exact_board_observed_raw_ordinary_store_trap_is_framed.
Qed.

End OrdinaryStoreTrapAdmissions.
