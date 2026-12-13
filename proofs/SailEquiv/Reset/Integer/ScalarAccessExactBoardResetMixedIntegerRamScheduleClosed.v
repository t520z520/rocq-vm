(** Closed cold-reset mixed-program wrapper.  The byte-bound bridge converts
    the recursive source encoding into per-step fetch certificates, and the
    checked upper adapter supplies the LUI/AUIPC paired round. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Machine Require Import Virt.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import
  SailPhysicalBus ScalarAccessBoardExactPma ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaRamOutcomeScheduleAppend
  ScalarAccessExactBoardMixedIntegerRamSchedule
  ScalarAccessExactBoardMixedIntegerRamCertificateFromGlobalBound
  ScalarAccessExactBoardMixedUpperRoundAdapter
  ScalarAccessExactBoardResetMixedIntegerRamSchedule.

Open Scope Z_scope.

Theorem scalar_exact_board_reset_mixed_integer_ram_schedule_from_encoding
    `{FloatOps} ram disk sectors steps :
  mixed_integer_source_encoding_certificate ram
    (hart_pc scalar_board_reset_hart) steps ->
  bv_unsigned (hart_pc scalar_board_reset_hart) +
    mixed_integer_byte_length steps <= 0x100000000 ->
  exists inputs boundaries observations sysf hf sf,
    scalar_exact_board_ram_outcome_schedule ram disk sectors
      (scalar_board_reset_sys 0x80000000 ram disk sectors)
      scalar_board_reset_hart
      (scalar_configure_exact_board_pma 0x80000000
        (scalar_board_reset_sail_state 0x80000000))
      inputs boundaries observations sysf hf /\
    length observations = length steps /\
    scalar_ram_outcome_last_state
      (scalar_configure_exact_board_pma 0x80000000
        (scalar_board_reset_sail_state 0x80000000)) boundaries = sf /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sysf hf sf /\
    mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf) =
      mkSailPhysicalMemory
        (sys_rom (scalar_board_reset_sys 0x80000000 ram disk sectors))
        (sys_ram (scalar_board_reset_sys 0x80000000 ram disk sectors)).
Proof.
  intros Hencoded Hbound.
  exact (scalar_exact_board_reset_mixed_integer_ram_schedule
    ram disk sectors steps
    (scalar_exact_board_mixed_upper_round_provider ram disk sectors)
    Hencoded Hbound).
Qed.
