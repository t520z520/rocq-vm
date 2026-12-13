(** Adapter-only concrete wrapper for appending any typed suffix after the
    exact cold-reset mixed compute/branch prefix.  The long suffix conclusion
    is inherited directly from the generic theorem rather than restated. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetIntegerBranchComputePureLean.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetBranchComputeRoundInterface.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetBranchComputeRoundDispatcher.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetRvcConcreteRoundAdapter.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetUpperConcreteRoundAdapter.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetBranchComputeBaseAluAdapter.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetBranchComputeBranchAdapter.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetBranchComputeAppendTypedSuffix.

Definition scalar_exact_board_reset_branch_compute_concrete_rounds
    `{FO : FloatOps} (ram : RamState) (disk : gmap Z byte) (sectors : Z) :=
  @scalar_exact_board_reset_branch_compute_round_dispatcher
    FO ram disk sectors
    (scalar_exact_board_reset_rvc_concrete_round_at ram disk sectors)
    (scalar_exact_board_reset_upper_concrete_round_at ram disk sectors)
    (scalar_exact_board_reset_basealu_forward_round_at ram disk sectors)
    (scalar_exact_board_reset_branch_compute_branch_round_at ram disk sectors).

Definition scalar_exact_board_reset_branch_compute_append_typed_suffix_concrete
    `{FO : FloatOps} (ram : RamState) (disk : gmap Z byte) (sectors : Z)
    (steps : list reset_branch_compute_step)
    (Hcert : reset_branch_compute_encoding_certificate
      ram scalar_board_reset_hart steps) :=
  @scalar_exact_board_reset_branch_compute_append_typed_suffix
    FO ram disk sectors steps
    (scalar_exact_board_reset_branch_compute_concrete_rounds ram disk sectors)
    Hcert.
