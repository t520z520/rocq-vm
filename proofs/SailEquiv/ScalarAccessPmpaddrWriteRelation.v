
(** * Full modeled PMP relation after an address-register write *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR PMP.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquivTor HartStateEquiv
  ScalarAccessPmpaddrWriteExact ScalarAccessPmpaddrWriteProjection
  Sv39EquivTlbFill.

Open Scope Z_scope.

Lemma scalar_pmpaddr_write_cfg_frame st n (value : word64) (i : Fin.t 16) :
  pmp_cfg (write_pmpaddr_idx st n value) i = pmp_cfg st i.
Proof.
  unfold write_pmpaddr_idx.
  destruct (lt_dec n 16) as [Hn|Hn]; [|reflexivity].
  destruct (pmpaddr_locked st (Fin.of_nat_lt Hn)); reflexivity.
Qed.

Lemma scalar_pmpaddr_write_other_frame st n (Hn : (n < 16)%nat) (value : word64) (i : Fin.t 16) :
  i <> Fin.of_nat_lt Hn ->
  pmp_addr (write_pmpaddr_idx st n value) i = pmp_addr st i.
Proof.
  intro Hother. unfold write_pmpaddr_idx.
  destruct (lt_dec n 16) as [Hw|Hw]; [|reflexivity].
  assert (Hfin : Fin.of_nat_lt Hw = Fin.of_nat_lt Hn) by apply Fin.of_nat_ext.
  rewrite Hfin.
  destruct (pmpaddr_locked st (Fin.of_nat_lt Hn)); [reflexivity|].
  cbn [pmp_addr]. now rewrite bool_decide_false.
Qed.

Lemma scalar_pmpaddr_lock_agrees_all cs s n (Hn : (n < 16)%nat) :
  R_pmp cs s ->
  (n = 15%nat -> Sail.pmpTORLocked (sail_pmpcfg s 16) = false) ->
  pmpaddr_locked (csr_pmp cs) (Fin.of_nat_lt Hn) =
    (Sail.pmpLocked (sail_pmpcfg s (Z.of_nat n)) ||
      Sail.pmpTORLocked (sail_pmpcfg s (Z.of_nat n + 1)))%bool.
Proof.
  intros Hrel Htail.
  destruct (lt_dec (S n) 16) as [Hnext|Hnext].
  - exact (scalar_pmpaddr_lock_agrees_with_successor cs s n Hn Hrel Hnext).
  - assert (Hlast : n = 15%nat) by lia.
    specialize (Htail Hlast). subst n.
    exact (scalar_pmpaddr_lock_agrees_last cs s Hn Hrel Htail).
Qed.

Lemma scalar_pmpaddr_write_selected_all cs s n (Hn : (n < 16)%nat) value :
  R_pmp cs s ->
  (n = 15%nat -> Sail.pmpTORLocked (sail_pmpcfg s 16) = false) ->
  pmp_addr (write_pmpaddr_idx (csr_pmp cs) n value) (Fin.of_nat_lt Hn) =
    scalar_sail_pmpaddr_write_value s (Z.of_nat n) value.
Proof.
  intros Hrel Htail.
  pose proof (scalar_pmpaddr_lock_agrees_all cs s n Hn Hrel Htail) as Hlock.
  pose proof (scalar_pmpaddr_at_of_nat cs s n Hn Hrel) as Hold.
  unfold scalar_sail_pmpaddr_write_value.
  rewrite scalar_pmp_write_addr_value_agrees, <- Hlock, <- Hold.
  unfold write_pmpaddr_idx.
  destruct (lt_dec n 16) as [Hw|Hw]; [|contradiction].
  assert (Hfin : Fin.of_nat_lt Hw = Fin.of_nat_lt Hn) by apply Fin.of_nat_ext.
  rewrite Hfin.
  destruct (pmpaddr_locked (csr_pmp cs) (Fin.of_nat_lt Hn)); [reflexivity|].
  cbn [pmp_addr]. now rewrite bool_decide_true.
Qed.

Lemma scalar_sail_pmpaddr_write_lookup_other s n value r :
  ST.register_beq r scalar_sail_pmpaddr_reg = false ->
  ST.register_lookup r (scalar_sail_pmpaddr_write_state s n value) =
    ST.register_lookup r s.
Proof. unfold scalar_sail_pmpaddr_write_state. apply register_lookup_set_other. Qed.

Lemma scalar_sail_pmpaddr_write_at s n value j :
  0 <= n < 16 -> 0 <= j < 64 ->
  sail_pmpaddr (scalar_sail_pmpaddr_write_state s n value) j =
    if Z.eq_dec j n then scalar_sail_pmpaddr_write_value s n value else sail_pmpaddr s j.
Proof.
  intros Hn Hj.
  unfold sail_pmpaddr. unfold scalar_sail_pmpaddr_write_state, scalar_sail_pmpaddr_reg.
  rewrite register_lookup_set_same, sv39_vec_access_dec_update by lia.
  reflexivity.
Qed.

Theorem scalar_pmpaddr_write_preserves_pmp_relation cs cs' s n value :
  (n < 16)%nat ->
  R_pmp cs s ->
  csr_pmp cs' = write_pmpaddr_idx (csr_pmp cs) n value ->
  (n = 15%nat -> Sail.pmpTORLocked (sail_pmpcfg s 16) = false) ->
  R_pmp cs' (scalar_sail_pmpaddr_write_state s (Z.of_nat n) value).
Proof.
  intros Hn Hrel Hsource Htail. constructor.
  - intro i. rewrite Hsource, scalar_pmpaddr_write_cfg_frame.
    unfold sail_pmpcfg_at.
    rewrite scalar_sail_pmpaddr_write_lookup_other by reflexivity.
    exact (R_pmp_cfg _ _ Hrel i).
  - intro i.
    set (j := proj1_sig (Fin.to_nat i)).
    assert (Hj : (j < 16)%nat) by exact (proj2_sig (Fin.to_nat i)).
    change (pmp_addr (csr_pmp cs') i =
      sail_pmpaddr (scalar_sail_pmpaddr_write_state s (Z.of_nat n) value) (Z.of_nat j)).
    rewrite scalar_sail_pmpaddr_write_at by lia.
    rewrite Hsource.
    destruct (Z.eq_dec (Z.of_nat j) (Z.of_nat n)) as [Heq | Hneq].
    + assert (Hi : i = Fin.of_nat_lt Hn).
      { apply Fin.to_nat_inj. rewrite Fin.to_nat_of_nat.
        change (j = n). lia. }
      rewrite Hi. exact (scalar_pmpaddr_write_selected_all cs s n Hn value Hrel Htail).
    + assert (Hi : i <> Fin.of_nat_lt Hn).
      { intro Hi. apply Hneq. unfold j. rewrite Hi, Fin.to_nat_of_nat. reflexivity. }
      rewrite (scalar_pmpaddr_write_other_frame _ _ Hn _ _ Hi).
      exact (R_pmp_addr _ _ Hrel i).
Qed.

Corollary sail_pmpaddr_write_preserves_pmp_relation fallback cs cs' s n value :
  (n < 16)%nat ->
  R_pmp cs s ->
  csr_pmp cs' = write_pmpaddr_idx (csr_pmp cs) n value ->
  (n = 15%nat -> Sail.pmpTORLocked (sail_pmpcfg s 16) = false) ->
  exists final trace, sail_run (with_registers fallback)
    (Sail.pmpWriteAddrReg (Z.of_nat n) value) s tt final trace /\ R_pmp cs' final.
Proof.
  intros Hn Hrel Hsource Htail.
  destruct (sail_pmpaddr_write_exact fallback s (Z.of_nat n) value ltac:(lia)) as (tr & Hr).
  exists (scalar_sail_pmpaddr_write_state s (Z.of_nat n) value), tr.
  split; [exact Hr |].
  exact (scalar_pmpaddr_write_preserves_pmp_relation cs cs' s n value Hn Hrel Hsource Htail).
Qed.


Corollary scalar_pmpaddr_write_preserves_slot16 s index value :
  Sail.pmpTORLocked (sail_pmpcfg s 16) = false ->
  Sail.pmpTORLocked (sail_pmpcfg (scalar_sail_pmpaddr_write_state s index value) 16) = false.
Proof.
  unfold sail_pmpcfg.
  rewrite scalar_sail_pmpaddr_write_lookup_other by reflexivity.
  exact (fun H => H).
Qed.

