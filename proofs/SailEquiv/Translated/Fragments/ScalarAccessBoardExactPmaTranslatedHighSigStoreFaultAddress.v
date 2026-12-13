(** * A first denied SIG byte determines the exact virtual trap address *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Hart PMP.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaTranslatedHighSigStoreSplitPmpPlan.

Open Scope Z_scope.

Lemma scalar_sig_split_store_first_pmp_fault_address cs eff count fault (high_va : vaddr) :
  let base := scalar_board_sig_version_write_pa_focused in
  (count = 4%nat \/ count = 6%nat) ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccStore base (S count) pma_mmio_attrs) = Some fault ->
  exists denied,
    0 <= denied < Z.of_nat (S count) /\
    scalar_fault_address high_va base fault = bv_add_Z high_va denied /\
    pmp_check (csr_pmp cs) eff fault W1 AccStore = false /\
    (forall i, 0 <= i < denied -> pmp_check (csr_pmp cs) eff (bv_add_Z base i) W1 AccStore = true).
Proof.
  intros base Hcount Hfault.
  destruct (scalar_sig_split_store_first_pmp_denied cs eff count fault Hcount Hfault)
    as (denied & Hbounds & Hphysical & Hdenied & Hprefix).
  exists denied. split; [exact Hbounds|]. split; [|split; assumption].
  assert (Hoffset : 0 <= denied < 7).
  { clear - Hcount Hbounds.
    destruct Hcount as [-> | ->]; cbn in Hbounds; lia. }
  assert (Hlinear : bv_unsigned fault = bv_unsigned base + denied).
  { rewrite Hphysical, bv_add_Z_unsigned.
    apply bv_wrap_small.
    change (bv_unsigned base) with 201326592.
    unfold bv_modulus. clear - Hoffset. lia. }
  unfold scalar_fault_address. rewrite Hlinear.
  replace (bv_unsigned base + denied - bv_unsigned base) with denied by lia.
  reflexivity.
Qed.
