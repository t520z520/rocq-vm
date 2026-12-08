(** * CLINT counter and pending bit immediately after the first timer wake *)
From Stdlib Require Import PeanoNat ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardWfiTimerCompare.

Open Scope Z_scope.

Lemma scalar_clint_mtime_at_first_compare st deadline :
  let count := scalar_ticks_until_compare st deadline in
  bv_unsigned (clint_mtime (Nat.iter count clint_tick st)) =
    Z.max (bv_unsigned (clint_mtime st)) (bv_unsigned deadline).
Proof.
  unfold scalar_ticks_until_compare.
  set (time := bv_unsigned (clint_mtime st)).
  set (compare := bv_unsigned deadline).
  destruct (Z_le_gt_dec compare time) as [Hready | Hwaiting].
  - assert (Hnow : Z.to_nat (compare - time) = O) by lia.
    rewrite Hnow, Z.max_l by exact Hready. reflexivity.
  - rewrite Z.max_r by lia.
    assert (Hcount : Z.of_nat (Z.to_nat (compare - time)) = compare - time).
    { apply Z2Nat.id. lia. }
    pose proof (bv_unsigned_in_range 64 deadline) as Hbound.
    change (0 <= compare < 2 ^ 64) in Hbound.
    rewrite scalar_clint_iter_mtime_unsigned.
    + change (time + Z.of_nat (Z.to_nat (compare - time)) = compare).
      rewrite Hcount. lia.
    + change (time + Z.of_nat (Z.to_nat (compare - time)) < 2 ^ 64).
      rewrite Hcount. lia.
Qed.

Lemma scalar_clint_mtime_after_first_compare st deadline :
  let count := scalar_ticks_until_compare st deadline in
  bv_unsigned (clint_mtime (Nat.iter (S count) clint_tick st)) =
    (Z.max (bv_unsigned (clint_mtime st)) (bv_unsigned deadline) + 1) mod 2 ^ 64.
Proof.
  intros count.
  change (bv_unsigned (bv_add_Z (clint_mtime (Nat.iter count clint_tick st)) 1) =
    (Z.max (bv_unsigned (clint_mtime st)) (bv_unsigned deadline) + 1) mod 2 ^ 64).
  rewrite bv_add_Z_unsigned.
  assert (Hsample : bv_unsigned (clint_mtime (Nat.iter count clint_tick st)) =
    Z.max (bv_unsigned (clint_mtime st)) (bv_unsigned deadline)).
  { exact (scalar_clint_mtime_at_first_compare st deadline). }
  rewrite Hsample. reflexivity.
Qed.

Corollary scalar_clint_mtip_after_first_wake st hid :
  let compare := clint_get_mtimecmp st hid in
  let count := scalar_clint_ticks_until_mtip st hid in
  let sampled := Z.max (bv_unsigned (clint_mtime st)) (bv_unsigned compare) in
  clint_get_mtip (Nat.iter (S count) clint_tick st) hid =
    bool_decide (bv_unsigned compare <= (sampled + 1) mod 2 ^ 64).
Proof.
  intros compare count sampled.
  unfold clint_get_mtip.
  rewrite scalar_clint_iter_mtimecmp.
  exact (f_equal (fun time => bool_decide (bv_unsigned compare <= time))
    (scalar_clint_mtime_after_first_compare st compare)).
Qed.

Corollary scalar_clint_mtip_after_first_wake_without_wrap st hid :
  let compare := clint_get_mtimecmp st hid in
  let sampled := Z.max (bv_unsigned (clint_mtime st)) (bv_unsigned compare) in
  sampled + 1 < 2 ^ 64 ->
  clint_get_mtip (Nat.iter (S (scalar_clint_ticks_until_mtip st hid)) clint_tick st) hid = true.
Proof.
  intros compare sampled Hrange.
  rewrite (scalar_clint_mtip_after_first_wake st hid).
  change (bool_decide (bv_unsigned compare <= (sampled + 1) mod 2 ^ 64) = true).
  pose proof (Z.le_max_r (bv_unsigned (clint_mtime st)) (bv_unsigned compare)) as Hcompare.
  change (bv_unsigned compare <= sampled) in Hcompare.
  pose proof (proj1 (bv_unsigned_in_range 64 compare)) as Hnonneg.
  rewrite Z.mod_small by lia.
  apply bool_decide_true. lia.
Qed.

Corollary scalar_clint_mtip_after_first_wake_at_wrap st hid :
  let compare := clint_get_mtimecmp st hid in
  let sampled := Z.max (bv_unsigned (clint_mtime st)) (bv_unsigned compare) in
  sampled + 1 = 2 ^ 64 ->
  clint_get_mtip (Nat.iter (S (scalar_clint_ticks_until_mtip st hid)) clint_tick st) hid =
    bool_decide (bv_unsigned compare = 0).
Proof.
  intros compare sampled Hwrap.
  rewrite (scalar_clint_mtip_after_first_wake st hid).
  change (bool_decide (bv_unsigned compare <= (sampled + 1) mod 2 ^ 64) =
    bool_decide (bv_unsigned compare = 0)).
  rewrite Hwrap, Z.mod_same by discriminate.
  pose proof (proj1 (bv_unsigned_in_range 64 compare)) as Hnonneg.
  destruct (Z.eq_dec (bv_unsigned compare) 0) as [Hzero | Hnonzero].
  - assert (Hle : bool_decide (bv_unsigned compare <= 0) = true)
      by (apply bool_decide_true; lia).
    assert (Heq : bool_decide (bv_unsigned compare = 0) = true)
      by (now apply bool_decide_true).
    now rewrite Hle, Heq.
  - assert (Hgt : bool_decide (bv_unsigned compare <= 0) = false)
      by (apply bool_decide_false; lia).
    assert (Hne : bool_decide (bv_unsigned compare = 0) = false)
      by (now apply bool_decide_false).
    now rewrite Hgt, Hne.
Qed.
