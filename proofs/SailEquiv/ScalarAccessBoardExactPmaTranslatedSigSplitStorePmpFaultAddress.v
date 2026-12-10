(** * Exact virtual fault location for a first denied byte in a split SIG store *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Hart PMP.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaTranslatedHighSigStoreSplitPmpPlan
  ScalarAccessBoardExactPmaTranslatedHighSigStoreFaultAddress.

Open Scope Z_scope.

(** The faulting byte is reported at its corresponding virtual byte.  The
    preceding bytes in the misaligned SIG transaction have passed PMP. *)
Theorem scalar_sig_version_split_store_first_denial_virtual_prefix
    cs eff count fault (high_va : vaddr) :
  (count = 4%nat \/ count = 6%nat) ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccStore
      scalar_board_sig_version_write_pa_focused (S count) pma_mmio_attrs) = Some fault ->
  exists denied,
    0 <= denied < Z.of_nat (S count) /\
    scalar_fault_address high_va scalar_board_sig_version_write_pa_focused fault =
      bv_add_Z high_va denied /\
    pmp_check (csr_pmp cs) eff fault W1 AccStore = false /\
    (forall i, 0 <= i < denied ->
      pmp_check (csr_pmp cs) eff
        (bv_add_Z scalar_board_sig_version_write_pa_focused i) W1 AccStore = true).
Proof.
  intros Hcount Hdenied.
  exact (scalar_sig_split_store_first_pmp_fault_address cs eff count fault high_va
    Hcount Hdenied).
Qed.
