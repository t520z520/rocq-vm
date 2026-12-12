(** Cold-reset wrapper for the mixed compute/branch control-flow schedule.
    Round behavior is supplied one step at a time by the adapters. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart CSR FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailPhysicalBus ScalarAccessBoardInitialBare ScalarAccessBoardExactPmaBoundary ICacheBoundary
  Sv39EquivPmpScan
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessExactBoardResetIntegerBranchComputePureLean
  ScalarAccessExactBoardResetBranchComputeRoundInterface
  ScalarAccessExactBoardResetBranchComputeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma ScalarAccessBoardExactPmaRamOutcomeScheduleAppend.
Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reset_branch_compute_closed
    `{FO : FloatOps} ram disk sectors steps
    (Hround : forall sys h s n x,
      reset_branch_compute_family_round_at ram disk sectors sys h s n x) :
  reset_branch_compute_encoding_certificate ram scalar_board_reset_hart steps ->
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
    reset_adapter_memory sysf =
      reset_adapter_memory (scalar_board_reset_sys 0x80000000 ram disk sectors) /\
    hf = fold_left (reset_branch_compute_next_hart ram) steps scalar_board_reset_hart.
Proof.
  intro Hcert.
  set (sys := scalar_board_reset_sys 0x80000000 ram disk sectors).
  set (h := scalar_board_reset_hart).
  set (s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000)).
  assert (Hinv : scalar_exact_board_fetch_fault_invariant ram disk sectors sys h s).
  { split; [apply rt_refl|].
    split; [apply icache_byte_matches_ram_empty|].
    apply scalar_exact_board_boundary_from_reset. lia. }
  assert (Hready : reset_branch_compute_ready h).
  { unfold reset_branch_compute_ready, h.
    refine (conj eq_refl (conj eq_refl (conj eq_refl _))).
    apply sv39_pmp_addresses_legal_init. }
  assert (Hpmp : csr_pmp (hart_csr h) =
      csr_pmp (hart_csr scalar_board_reset_hart)) by reflexivity.
  destruct (scalar_exact_board_reset_branch_compute_encoding_schedule
      ram disk sectors Hround sys h s 0 steps Hinv Hready Hpmp Hcert)
    as (inputs & boundaries & observations & sysf & hf & sf
      & Hschedule & Hlength & Hlast & Hinvf & Hmemory & Hfinalhart).
  exists inputs, boundaries, observations, sysf, hf, sf.
  exact (conj Hschedule
    (conj Hlength (conj Hlast (conj Hinvf (conj Hmemory Hfinalhart))))).
Qed.
