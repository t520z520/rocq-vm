(** * Architectural endpoint of a source illegal instruction at board reset *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.

Open Scope Z_scope.

Lemma scalar_exact_board_reset_illegal_source_endpoint filled (tval : word64) :
  let reset := scalar_board_reset_hart in
  let trapped := apply_trap (set_icache (set_tlb reset (hart_tlb reset)) filled)
    false (exception_code ExcIllegalInstr) tval in
  hart_pc trapped = Z_to_bv 64 0 /\
  csr_mepc (hart_csr trapped) = hart_pc reset /\
  csr_mcause (hart_csr trapped) = Z_to_bv 64 (exception_code ExcIllegalInstr) /\
  csr_mtval (hart_csr trapped) = tval.
Proof.
  cbv zeta.
  split; [apply bv_eq; vm_compute; reflexivity|].
  split; [apply bv_eq; vm_compute; reflexivity|].
  split; [apply bv_eq; vm_compute; reflexivity|reflexivity].
Qed.
