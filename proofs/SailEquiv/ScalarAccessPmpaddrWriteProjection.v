
(** * Source and Sail projections for PMP address writes below the last slot *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR PMP.
From RocqVMProofs.SailEquiv Require Import SailBridge HartStateEquiv PmpEquivTor
  ScalarAccessPmpScan ScalarAccessPmpaddrWriteExact.

Open Scope Z_scope.

Lemma scalar_pmpcfg_at_of_nat cs s n (Hn : (n < 16)%nat) :
  R_pmp cs s ->
  pmp_cfg (csr_pmp cs) (Fin.of_nat_lt Hn) = sail_pmpcfg s (Z.of_nat n).
Proof.
  intro Hrel.
  rewrite (R_pmp_cfg _ _ Hrel (Fin.of_nat_lt Hn)).
  unfold sail_pmpcfg_at, sail_pmpcfg.
  now rewrite Fin.to_nat_of_nat.
Qed.

Lemma scalar_pmpaddr_at_of_nat cs s n (Hn : (n < 16)%nat) :
  R_pmp cs s ->
  pmp_addr (csr_pmp cs) (Fin.of_nat_lt Hn) = sail_pmpaddr s (Z.of_nat n).
Proof.
  intro Hrel.
  rewrite (R_pmp_addr _ _ Hrel (Fin.of_nat_lt Hn)).
  unfold sail_pmpaddr_at, sail_pmpaddr.
  now rewrite Fin.to_nat_of_nat.
Qed.

Theorem scalar_pmpaddr_lock_agrees_with_successor cs s n (Hn : (n < 16)%nat) :
  R_pmp cs s ->
  (S n < 16)%nat ->
  pmpaddr_locked (csr_pmp cs) (Fin.of_nat_lt Hn) =
    (Sail.pmpLocked (sail_pmpcfg s (Z.of_nat n)) ||
      Sail.pmpTORLocked (sail_pmpcfg s (Z.of_nat n + 1)))%bool.
Proof.
  intros Hrel Hsuccessor.
  unfold pmpaddr_locked.
  rewrite Fin.to_nat_of_nat.
  cbn beta iota zeta.
  destruct (lt_dec (S n) 16) as [Hnext | Hnext]; [|contradiction].
  rewrite (scalar_pmpcfg_at_of_nat cs s n Hn Hrel).
  rewrite (scalar_pmpcfg_at_of_nat cs s (S n) Hnext Hrel), Nat2Z.inj_succ.
  rewrite ScalarAccessPmpScan.scalar_pmp_locked_eq, scalar_pmp_tor_locked_agrees.
  reflexivity.
Qed.

Theorem scalar_pmpaddr_write_selected_with_successor cs s n (Hn : (n < 16)%nat) value :
  R_pmp cs s ->
  (S n < 16)%nat ->
  pmp_addr (write_pmpaddr_idx (csr_pmp cs) n value) (Fin.of_nat_lt Hn) =
    scalar_sail_pmpaddr_write_value s (Z.of_nat n) value.
Proof.
  intros Hrel Hnext.
  pose proof (scalar_pmpaddr_lock_agrees_with_successor cs s n Hn Hrel Hnext) as Hlock.
  pose proof (scalar_pmpaddr_at_of_nat cs s n Hn Hrel) as Hold.
  unfold scalar_sail_pmpaddr_write_value.
  rewrite scalar_pmp_write_addr_value_agrees, <- Hlock, <- Hold.
  unfold write_pmpaddr_idx.
  destruct (lt_dec n 16) as [Hw | Hw]; [|contradiction].
  assert (Hfin : Fin.of_nat_lt Hw = Fin.of_nat_lt Hn) by apply Fin.of_nat_ext.
  rewrite Hfin.
  destruct (pmpaddr_locked (csr_pmp cs) (Fin.of_nat_lt Hn)); [reflexivity|].
  cbn [pmp_addr]. now rewrite bool_decide_true.
Qed.

Theorem scalar_pmpaddr_lock_agrees_last cs s (Hn : (15 < 16)%nat) :
  R_pmp cs s ->
  Sail.pmpTORLocked (sail_pmpcfg s 16) = false ->
  pmpaddr_locked (csr_pmp cs) (Fin.of_nat_lt Hn) =
    (Sail.pmpLocked (sail_pmpcfg s 15) || Sail.pmpTORLocked (sail_pmpcfg s 16))%bool.
Proof.
  intros Hrel Htail.
  unfold pmpaddr_locked.
  rewrite Fin.to_nat_of_nat. cbn beta iota zeta.
  destruct (lt_dec 16 16); [lia|].
  rewrite (scalar_pmpcfg_at_of_nat cs s 15 Hn Hrel).
  rewrite Htail, ScalarAccessPmpScan.scalar_pmp_locked_eq.
  reflexivity.
Qed.

