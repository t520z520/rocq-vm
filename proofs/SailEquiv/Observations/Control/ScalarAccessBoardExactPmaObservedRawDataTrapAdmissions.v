(** * Admit raw data traps with the served fetch recovered from observation *)
From Stdlib Require Import ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaRawDataTrapFromObservation
  ScalarAccessBoardExactPmaRawRamOutcomeSchedule
  ScalarAccessBoardExactPmaComputedRamOutcomeReplay
  ScalarAccessBoardExactPmaOrdinaryStoreTrapAdmissions
  ScalarAccessBoardExactPmaMixedWaitingReplay.

Section ObservedRawDataTrapAdmissions.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_observed_raw_data_trap_input i s mem : Prop :=
  scalar_exact_board_raw_trap_from_observation_input initial_ram disk sectors
    scalar_exact_board_observed_paged_load_routes i s mem \/
  scalar_exact_board_raw_trap_from_observation_input initial_ram disk sectors
    scalar_exact_board_observed_ordinary_store_routes i s mem \/
  scalar_exact_board_raw_trap_from_observation_input initial_ram disk sectors
    scalar_exact_board_observed_bare_aligned_load_routes i s mem.

Theorem scalar_exact_board_observed_raw_data_trap_is_framed i s mem :
  scalar_exact_board_observed_raw_data_trap_input i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intros [Hpaged | [Hstore | Hbare]].
  - now apply scalar_exact_board_observed_paged_load_from_step_is_framed.
  - now apply scalar_exact_board_observed_ordinary_store_from_step_is_framed.
  - now apply scalar_exact_board_observed_bare_aligned_load_from_step_is_framed.
Qed.

Theorem scalar_exact_board_computed_ram_outcome_admits_observed_raw_data_trap i s mem :
  scalar_exact_board_observed_raw_data_trap_input i s mem ->
  scalar_exact_board_computed_ram_outcome_admissible initial_ram disk sectors i s mem.
Proof.
  intro Htrap.
  apply scalar_exact_board_computed_ram_outcome_admits_framed.
  now apply scalar_exact_board_observed_raw_data_trap_is_framed.
Qed.

Theorem scalar_exact_board_mixed_waiting_admits_observed_raw_data_trap i s mem :
  scalar_exact_board_observed_raw_data_trap_input i s mem ->
  scalar_exact_board_mixed_waiting_admissible initial_ram disk sectors i s mem.
Proof.
  intro Htrap.
  right. right.
  now apply scalar_exact_board_observed_raw_data_trap_is_framed.
Qed.

End ObservedRawDataTrapAdmissions.
