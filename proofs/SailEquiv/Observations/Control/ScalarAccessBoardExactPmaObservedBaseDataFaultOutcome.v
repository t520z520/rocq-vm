(** * Typed base data faults in the exact labelled RAM outcome replay *)
From Stdlib Require Import ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaRawRamOutcomeSchedule
  ScalarAccessBoardExactPmaObservedRawDataTrapAdmissions
  ScalarAccessBoardExactPmaRawBareMisalignedLoadTrap
  ScalarAccessBoardExactPmaRawBareMisalignedLoadPmpTrap.

Section ObservedBaseDataFaultOutcome.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

(** The first admission covers paged LOAD, ordinary STORE and Bare
    aligned LOAD. The remaining admissions handle Bare misaligned LOAD
    range denial and a denied PMP chunk in board RAM. *)
Definition scalar_exact_board_observed_base_data_fault_input i s mem : Prop :=
  scalar_exact_board_observed_raw_data_trap_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_bare_misaligned_load_trap_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_bare_misaligned_load_pmp_trap_input initial_ram disk sectors i s mem.

Theorem scalar_exact_board_observed_base_data_fault_is_framed i s mem :
  scalar_exact_board_observed_base_data_fault_input i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intros [Hraw | [Hpma | Hpmp]].
  - now apply scalar_exact_board_observed_raw_data_trap_is_framed.
  - now apply scalar_exact_board_observed_bare_misaligned_load_trap_is_framed.
  - now apply scalar_exact_board_observed_bare_misaligned_load_pmp_trap_is_framed.
Qed.

Theorem scalar_exact_board_observed_base_data_fault_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_base_data_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm Hfault Hrun.
  apply (scalar_exact_board_raw_ram_outcome_schedule_matcher initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hpmm); [|exact Hrun].
  right. now apply scalar_exact_board_observed_base_data_fault_is_framed.
Qed.

End ObservedBaseDataFaultOutcome.
