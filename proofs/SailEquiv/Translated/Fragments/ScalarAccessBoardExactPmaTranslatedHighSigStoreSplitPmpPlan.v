(** * The first PMP-denied byte in a five- or seven-byte SIG store *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Hart PMP.
From RocqVMProofs.SailEquiv Require Import ScalarAccessWritePmpFault
  ScalarAccessBoardSigStoreRouteFocused.

Open Scope Z_scope.

Lemma scalar_sig_split_store_first_pmp_denied cs eff count fault :
  let base := scalar_board_sig_version_write_pa_focused in
  (count = 4%nat \/ count = 6%nat) ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccStore base (S count) pma_mmio_attrs) = Some fault ->
  exists denied,
    0 <= denied < Z.of_nat (S count) /\
    fault = bv_add_Z base denied /\
    pmp_check (csr_pmp cs) eff fault W1 AccStore = false /\
    (forall i, 0 <= i < denied -> pmp_check (csr_pmp cs) eff (bv_add_Z base i) W1 AccStore = true).
Proof.
  intros base Hcount Hfault.
  assert (Hodd : scalar_aligned_odd_range base (S count) = false).
  { unfold base. destruct Hcount as [-> | ->]; reflexivity. }
  assert (Hwidth : scalar_uniform_width base (S count) = W1).
  { unfold base. destruct Hcount as [-> | ->]; reflexivity. }
  set (checks := scalar_physical_checks cs eff AccStore base (S count) pma_mmio_attrs).
  assert (Hnth : forall i,
    (i < S count)%nat ->
    let addr := bv_add_Z base (Z.of_nat i) in
    nth_error checks i = Some (addr, W1, pmp_check (csr_pmp cs) eff addr W1 AccStore)).
  { intros i Hi addr. unfold checks, scalar_physical_checks.
    rewrite Hodd, Hwidth. cbn [width_bytes].
    assert (Hlt : (i <? S count)%nat = true) by now apply Nat.ltb_lt.
    rewrite Nat.div_1_r, nth_error_map, nth_error_seq, Hlt.
    cbn [Nat.add option_map]. rewrite Nat.mul_1_r. reflexivity. }
  destruct (scalar_first_denied_index checks fault Hfault) as (index & w & Hindex & Hprefix).
  assert (Hbound : (index < S count)%nat).
  { assert (Hne : nth_error checks index <> None) by (rewrite Hindex; discriminate).
    apply nth_error_Some in Hne. unfold checks, scalar_physical_checks in Hne.
    rewrite length_map, length_seq, Hwidth in Hne. cbn [width_bytes] in Hne.
    now rewrite Nat.div_1_r in Hne. }
  pose proof (Hnth index Hbound) as Hactual.
  cbv zeta in Hactual. rewrite Hindex in Hactual.
  assert (Haddr : fault = bv_add_Z base (Z.of_nat index)) by congruence.
  assert (Hdenied : pmp_check (csr_pmp cs) eff fault W1 AccStore = false).
  { rewrite Haddr.
    pose proof (f_equal (option_map snd) Hactual) as Hdecision.
    now inversion Hdecision. }
  exists (Z.of_nat index). split; [clear - Hbound; lia|].
  split; [exact Haddr|]. split; [exact Hdenied|].
  intros i Hi.
  assert (Hbefore : (Z.to_nat i < index)%nat) by lia.
  pose proof (Hnth (Z.to_nat i) ltac:(clear - Hbefore Hbound; lia)) as Hentry.
  cbv zeta in Hentry. rewrite Z2Nat.id in Hentry by lia.
  exact (Hprefix (Z.to_nat i) _ Hbefore Hentry).
Qed.
