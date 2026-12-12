From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast Hart CSR Decode FloatOps PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro.
From RocqVMProofs.SailEquiv Require Import UpperBranchComposition.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetIntegerBranchComputePureLean.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetBranchComputeRoundInterface.
From RocqVMProofs.SailEquiv Require Import BareFetch RamChunks DecodeEquiv_Branch.
From RocqVMProofs.SailEquiv Require Import RvcBaseHalfwordFamilies SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareBranchMatchedRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareBranchResidueTwoRound.
Import ListNotations.
Open Scope Z_scope.

(** Branch rounds use the same predicted endpoint for both fetch geometries. *)
Theorem scalar_exact_board_reset_branch_compute_branch_round_at `{FloatOps}
    initial_ram disk sectors sys h s n op imm12 rs1 rs2 :
  reset_branch_compute_family_round_at initial_ram disk sectors sys h s n
    (ResetComputeBranch op imm12 rs1 rs2).
Proof.
  intros Hinv Hready Hhead.
  cbn [reset_branch_compute_head] in Hhead.
  destruct Hhead as (Hword & Hgeometry).
  destruct Hgeometry as [(Hrem & Hrange & Hpmp)|(Hrem & Hr0 & Hr1 & Hp0 & Hp1)].
  - assert (Hbranch_head : scalar_bare_branch_head (sys_ram sys)
        (csr_pmp (hart_csr h)) (hart_pc h) op imm12 rs1 rs2).
    { unfold scalar_bare_branch_head. repeat split; assumption. }
    destruct (scalar_exact_board_bare_branch_matched_round
      initial_ram disk sectors sys h s n op imm12 rs1 rs2
      Hinv Hready Hbranch_head)
      as (h' & sys' & final & trace & Hpc & Hpmp' & Hready'
        & Hram' & Hmem' & Htyped & Hrun & Hnext).
    subst h'.
    exists sys', final, trace,
      (mkHartMacroObservation HRetired (fetch32_txns (sys_ram sys) (hart_pc h))).
    split; [reflexivity|]. split; [exact Hpmp'|]. split; [exact Hready'|].
    split; [exact Hram'|]. split; [exact Hmem'|]. split; [exact Htyped|exact Hrun].
  - assert (Hbase : is_compressed (ram_half (sys_ram sys) (hart_pc h)) = false).
    { apply ram_word32_not_compressed. rewrite Hword. apply encode_branch_low_two. }
    assert (Hbranch_head : scalar_bare_branch_residue_two_head (sys_ram sys)
        (csr_pmp (hart_csr h)) (hart_pc h) op imm12 rs1 rs2).
    { unfold scalar_bare_branch_residue_two_head. repeat split; assumption. }
    destruct (scalar_exact_board_bare_residue_two_branch_matched_round
      initial_ram disk sectors sys h s n op imm12 rs1 rs2
      Hinv Hready Hbranch_head)
      as (h' & sys' & final & trace & Hpc & Hpmp' & Hready'
        & Hram' & Hmem' & Htyped & Hrun & Hnext).
    subst h'.
    exists sys', final, trace,
      (mkHartMacroObservation HRetired (fetch32_txns (sys_ram sys) (hart_pc h))).
    split; [reflexivity|]. split; [exact Hpmp'|]. split; [exact Hready'|].
    split; [exact Hram'|]. split; [exact Hmem'|]. split; [exact Htyped|exact Hrun].
Qed.
