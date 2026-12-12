(** Convenience form of the reset RVC schedule theorem: only the recursive
    RAM encoding and one global upper bound are supplied. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma SailPhysicalBus
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaRamOutcomeScheduleAppend
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessExactBoardResetRvcProgramFromLength
  ScalarAccessExactBoardResetRvcProgram.

Open Scope Z_scope.

Theorem scalar_exact_board_reset_rvc_program_schedule_from_global_bound
    `{FloatOps} ram disk sectors code :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  scalar_bare_rvc_ram_encoded ram (hart_pc h) code ->
  bv_unsigned (hart_pc h) + 2 * Z.of_nat (length code) <= 0x100000000 ->
  exists inputs boundaries observations sysf hf sf,
    scalar_exact_board_ram_outcome_schedule ram disk sectors sys h s
      inputs boundaries observations sysf hf /\
    length observations = length code /\
    scalar_ram_outcome_last_state s boundaries = sf /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sysf hf sf /\
    mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf) =
      mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Proof.
  intros sys h s Hencoded Hbound.
  assert (Hpc : bv_unsigned (hart_pc h) = 0x80000000) by reflexivity.
  assert (Hbase : 0x80000000 <= bv_unsigned (hart_pc h)) by lia.
  assert (Hresidue : Z.rem (bv_unsigned (hart_pc h)) 4 = 0 \/
                     Z.rem (bv_unsigned (hart_pc h)) 4 = 2).
  { left. change (Z.rem (bv_unsigned (hart_pc scalar_board_reset_hart)) 4 = 0).
    apply scalar_board_reset_pc_aligned. }
  pose proof
    (scalar_bare_rvc_ram_program_from_global_bound ram code (hart_pc h)
      Hencoded Hbase Hbound Hresidue) as Hprogram.
  exact (scalar_exact_board_reset_rvc_program_schedule ram disk sectors code
    Hprogram).
Qed.
