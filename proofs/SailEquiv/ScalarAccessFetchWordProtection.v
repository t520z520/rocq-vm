(** * Word-aligned fetch footprints select the same PMP entry *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import PMP.

Open Scope Z_scope.

Local Lemma scalar_pmp_trailing_ones_nonnegative count addr :
  0 <= count_trailing_ones count addr.
Proof.
  revert addr. induction count; intros addr; cbn [count_trailing_ones]; [lia|].
  destruct (Z.testbit addr 0); [specialize (IHcount (Z.shiftr addr 1)); lia|lia].
Qed.

Local Opaque count_trailing_ones.
Local Lemma scalar_pmp_shift_two (addr : Z) :
  Z.shiftl addr 2 = 4 * addr.
Proof. rewrite Z.shiftl_mul_pow2 by lia. lia. Qed.

Local Lemma scalar_pmp_entry_word_boundaries st i lo hi :
  pmp_entry_range st i = Some (lo, hi) ->
  exists l u, lo = 4 * l /\ hi = 4 * u.
Proof.
  unfold pmp_entry_range.
  destruct (pmpcfg_mode (pmp_cfg st i)); [discriminate| | |].
  - destruct (Fin.to_nat i) as [[|n] Hn].
    + destruct (bool_decide (0 < Z.shiftl (bv_unsigned (pmp_addr st i)) 2));
        [|discriminate].
      intros H. inversion H; subst. exists 0, (bv_unsigned (pmp_addr st i)).
      rewrite scalar_pmp_shift_two. split; reflexivity.
    + destruct (bool_decide (_ < _)); [|discriminate].
      intros H. inversion H; subst. rewrite !scalar_pmp_shift_two.
      eexists _, _. split; reflexivity.
  - intros H. inversion H; subst. rewrite !scalar_pmp_shift_two.
    exists (bv_unsigned (pmp_addr st i)), (bv_unsigned (pmp_addr st i) + 1).
    split; lia.
  - intros H. inversion H; subst. rewrite !scalar_pmp_shift_two.
    set (k := count_trailing_ones 54 (bv_unsigned (pmp_addr st i))).
    assert (Hk : 0 <= k) by apply scalar_pmp_trailing_ones_nonnegative.
    replace (k + 3) with (2 + (k + 1)) by lia.
    rewrite Z.pow_add_r by lia.
    set (l := Z.land _ _). exists l, (l + 2 ^ (k + 1)). split; lia.
Qed.

Local Lemma scalar_pmp_match_word_halves range q :
  (forall lo hi, range = Some (lo, hi) -> exists l u, lo = 4 * l /\ hi = 4 * u) ->
  pmp_match_range range (4 * q) 4 = pmp_match_range range (4 * q) 2 /\
  pmp_match_range range (4 * q) 4 = pmp_match_range range (4 * q + 2) 2.
Proof.
  intro H. destruct range as [[lo hi]|]; [|now split].
  destruct (H lo hi eq_refl) as (l & u & -> & ->).
  unfold pmp_match_range.
  destruct (bool_decide (4 * q + 4 <= 4 * l \/ 4 * u <= 4 * q)) eqn:Hdisjoint.
  - apply bool_decide_eq_true_1 in Hdisjoint.
    rewrite !bool_decide_true by (destruct Hdisjoint; [left; lia|right; lia]).
    now split.
  - apply bool_decide_eq_false_1 in Hdisjoint.
    rewrite (bool_decide_false (4 * q + 2 <= 4 * l \/ 4 * u <= 4 * q)),
      (bool_decide_false (4 * q + 2 + 2 <= 4 * l \/ 4 * u <= 4 * q + 2))
      by (intro Hbad; apply Hdisjoint; destruct Hbad; [left; lia|right; lia]).
    destruct (bool_decide (4 * l <= 4 * q /\ 4 * q + 4 <= 4 * u)) eqn:Hfull.
    + apply bool_decide_eq_true_1 in Hfull as [Hlo Hhi].
      rewrite !bool_decide_true by (split; lia). now split.
    + apply bool_decide_eq_false_1 in Hfull.
      rewrite !bool_decide_false by (intros [Hlo Hhi]; apply Hfull; split; lia).
      now split.
Qed.

Theorem scalar_pmp_word_fetch_matches_halves st priv (pa : paddr) :
  bv_unsigned pa mod 4 = 0 ->
  bv_unsigned pa + 4 < bv_modulus 64 ->
  pmp_check st priv pa W4 AccFetch = pmp_check st priv pa W2 AccFetch /\
  pmp_check st priv pa W4 AccFetch = pmp_check st priv (bv_add_Z pa 2) W2 AccFetch.
Proof.
  intros Halign Hrange.
  unfold pmp_check.
  change (pmp_check_loop st priv (bv_unsigned pa) 4 AccFetch all_pmp_indices =
    pmp_check_loop st priv (bv_unsigned pa) 2 AccFetch all_pmp_indices /\
    pmp_check_loop st priv (bv_unsigned pa) 4 AccFetch all_pmp_indices =
    pmp_check_loop st priv (bv_unsigned (bv_add_Z pa 2)) 2 AccFetch all_pmp_indices).
  assert (Hhi : bv_unsigned (bv_add_Z pa 2) = bv_unsigned pa + 2).
  { rewrite bv_add_Z_unsigned, bv_wrap_small; [reflexivity|].
    pose proof (bv_unsigned_in_range 64 pa). lia. }
  rewrite Hhi.
  pose proof (Z.div_mod (bv_unsigned pa) 4 ltac:(lia)) as Heq.
  rewrite Halign, Z.add_0_r in Heq.
  rewrite Heq. generalize all_pmp_indices. intro indices.
  induction indices as [|i rest [IHlo IHhi]]; [now split|].
  cbn [pmp_check_loop].
  destruct (scalar_pmp_match_word_halves (pmp_entry_range st i) (bv_unsigned pa / 4)
    (scalar_pmp_entry_word_boundaries st i)) as [Hlo Hhi'].
  rewrite <- Hlo, <- Hhi'.
  destruct (pmp_match_range (pmp_entry_range st i) (4 * (bv_unsigned pa / 4)) 4);
    now split.
Qed.

Lemma scalar_board_word_range_matches_low_half size (pa : paddr) :
  size mod 4 = 0 ->
  bv_unsigned pa mod 4 = 0 ->
  range_contains 0x80000000 size pa W4 = range_contains 0x80000000 size pa W2.
Proof.
  intros Hsize Halign. unfold range_contains.
  change (bool_decide (0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + 4 <= 0x80000000 + size)
    = bool_decide (0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + 2 <= 0x80000000 + size)).
  pose proof (Z.div_mod size 4 ltac:(lia)) as Hsizes.
  pose proof (Z.div_mod (bv_unsigned pa) 4 ltac:(lia)) as Hpa.
  rewrite Hsize in Hsizes. rewrite Halign in Hpa.
  destruct (bool_decide (_ /\ _)) eqn:Hword.
  - apply bool_decide_eq_true_1 in Hword as [Hlo Hhi].
    symmetry. apply bool_decide_true. split; lia.
  - apply bool_decide_eq_false_1 in Hword.
    symmetry. apply bool_decide_false. intros [Hlo Hhi]. apply Hword. split; lia.
Qed.
