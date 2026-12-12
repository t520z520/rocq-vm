(** Low-closure dispatcher for the four concrete reset compute/branch round
    adapters.  This file imports only the shared family interface; clients
    can provide the four already-checked (or separately compiled) families
    without combining their dependency closures in one module. *)
From Stdlib Require Import ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessExactBoardResetBranchComputeRoundInterface ScalarAccessExactBoardResetIntegerBranchComputePureLean.

Section ResetBranchComputeRoundDispatcher.
  Context `{FO : FloatOps}.
  Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

  Theorem scalar_exact_board_reset_branch_compute_round_dispatcher
      (Hrvc : forall sys h s n insn body rd,
        reset_branch_compute_family_round_at initial_ram disk sectors sys h s n
          (ResetComputeRvc insn body rd))
      (Hupper : forall sys h s n kind uimm rd,
        reset_branch_compute_family_round_at initial_ram disk sectors sys h s n
          (ResetComputeUpper kind uimm rd))
      (Hbase : forall sys h s n op rd,
        reset_branch_compute_family_round_at initial_ram disk sectors sys h s n
          (ResetComputeBaseAlu op rd))
      (Hbranch : forall sys h s n op imm12 rs1 rs2,
        reset_branch_compute_family_round_at initial_ram disk sectors sys h s n
          (ResetComputeBranch op imm12 rs1 rs2)) :
    forall sys h s n x,
      reset_branch_compute_family_round_at initial_ram disk sectors sys h s n x.
  Proof.
    intros sys h s n x.
    destruct x as [insn body rd | kind uimm rd | op rd | op imm12 rs1 rs2].
    - exact (Hrvc sys h s n insn body rd).
    - exact (Hupper sys h s n kind uimm rd).
    - exact (Hbase sys h s n op rd).
    - exact (Hbranch sys h s n op imm12 rs1 rs2).
  Qed.
End ResetBranchComputeRoundDispatcher.
