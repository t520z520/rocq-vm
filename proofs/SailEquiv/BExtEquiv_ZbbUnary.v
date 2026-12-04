From Stdlib Require Import ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import riscv_extras sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart IntArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge SailWordOps
  BExtEquiv_Op BExtEquiv_Zbs.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.
Open Scope Z_scope.

Lemma bit_extract_bv_gen (n : Z) (b : mword n) (i : Z)
    (Hi : 0 <= i < n) :
  @bv_unsigned 1 (@bv_extract (Z.to_N n) (Z.to_N i) 1 b) =
    Z.b2z (Z.testbit (bv_unsigned b) i).
Proof.
  rewrite bv_extract_unsigned.
  rewrite Z2N.id by lia.
  rewrite bv_wrap_land.
  cbn [Z.of_N].
  change (Z.ones 1) with 1.
  rewrite land_one_eq_b2z.
  f_equal.
  pose proof (Z.shiftr_spec (bv_unsigned b) i 0 ltac:(lia)) as H.
  rewrite Z.add_0_l in H.
  exact H.
Qed.

Lemma access_bit_gen (n : Z) (b : mword n) (i : Z)
    (Hi : 0 <= i < n) :
  @eq_vec 1 (@access_vec_dec n b i) (@mword_of_int 1 1) =
    Z.testbit (bv_unsigned b) i.
Proof.
  unfold access_vec_dec, access_mword_dec, MachineWord.slice.
  change (@eq_vec 1 (@bv_extract (Z.to_N n) (Z.to_N i) 1 b) (@mword_of_int 1 1) =
    Z.testbit (bv_unsigned b) i).
  change (@mword_of_int 1 1) with (@Z_to_bv 1 1).
  unfold eq_vec, MachineWord.eqb.
  destruct (Z.testbit (bv_unsigned b) i) eqn:Hb.
  - apply bool_decide_eq_true_2.
    apply bv_eq.
    change (@bv_unsigned 1 (@bv_extract (Z.to_N n) (Z.to_N i) 1 b) =
      @bv_unsigned 1 (@Z_to_bv 1 1)).
    rewrite (bit_extract_bv_gen n b i Hi).
    rewrite (Z_to_bv_small 1 1) by (change (0 <= 1 < 2 ^ 1); lia).
    rewrite Hb. reflexivity.
  - apply bool_decide_eq_false_2.
    intro H.
    apply bv_eq in H.
    change (@bv_unsigned 1 (@bv_extract (Z.to_N n) (Z.to_N i) 1 b) =
      @bv_unsigned 1 (@Z_to_bv 1 1)) in H.
    rewrite (bit_extract_bv_gen n b i Hi) in H.
    rewrite (Z_to_bv_small 1 1) in H by (change (0 <= 1 < 2 ^ 1); lia).
    rewrite Hb in H.
    discriminate H.
Qed.

Definition zbit {n : Z} (b : mword n) (i : Z) : bool :=
  Z.testbit (bv_unsigned b) i.

Definition zbitn {n : Z} (b : mword n) (i : nat) : bool :=
  zbit b (Z.of_nat i).

Fixpoint clz_down (k : nat) {N : Z} (b : mword N) (i : nat) : Z :=
  match i with
  | O => if zbitn b 0 then Z.of_nat k else Z.of_nat k + 1
  | S i' => if zbitn b i then Z.of_nat k - Z.of_nat i else clz_down k b i'
  end.

Lemma clz_down_step (k : nat) {N : Z} (b : mword N) (i : nat) :
  clz_down k b (S i) =
    if zbitn b (S i) then Z.of_nat k - Z.of_nat (S i) else clz_down k b i.
Proof.
  destruct i; reflexivity.
Qed.

Fixpoint clz_suffix (k : nat) {N : Z} (b : mword N)
    (fuel : nat) (i : nat) (acc : Z) : Z :=
  match fuel with
  | O => acc
  | S f =>
      clz_suffix k b f (S i)
        (if zbitn b i then Z.of_nat k - Z.of_nat i else acc)
  end.

Lemma clz_suffix_add (k : nat) {N : Z} (b : mword N) (fuel i : nat) :
  clz_suffix k b fuel (S i) (clz_down k b i) =
    clz_down k b (i + fuel).
Proof.
  revert i. induction fuel as [|f IH]; intro i.
  - rewrite Nat.add_0_r. reflexivity.
  - cbn [clz_suffix].
    rewrite <- clz_down_step.
    replace (i + S f)%nat with (S i + f)%nat by lia.
    apply IH.
Qed.

Lemma clz_suffix_full (k : nat) {N : Z} (b : mword N) :
  clz_suffix k b (S k) 0 (Z.of_nat k + 1) = clz_down k b k.
Proof.
  cbn [clz_suffix].
  replace (if zbitn b 0 then Z.of_nat k - Z.of_nat 0 else Z.of_nat k + 1)
    with (clz_down k b 0) by (cbn [clz_down]; destruct (zbitn b 0); lia).
  replace (0 + k)%nat with k by lia.
  now rewrite clz_suffix_add.
Qed.

Lemma foreach_Z_up'_unroll (Vars : Type) (from to step off : Z)
    (n : nat) (vars : Vars) (body : Z -> Vars -> Vars) :
  from + off <= to ->
  @foreach_Z_up' Vars from to step off (S n) vars body =
    @foreach_Z_up' Vars from to step (off + step) n (body (from + off) vars) body.
Proof.
  intro H. cbn [foreach_Z_up'].
  rewrite (Zle_imp_le_bool _ _ H).
  reflexivity.
Qed.

Lemma foreach_Z_up'_stop (Vars : Type) (from to step off : Z)
    (n : nat) (vars : Vars) (body : Z -> Vars -> Vars) :
  ~ from + off <= to ->
  @foreach_Z_up' Vars from to step off n vars body = vars.
Proof.
  intro H.
  assert (Hlt : to < from + off) by lia.
  destruct n; cbn [foreach_Z_up'];
    rewrite (proj2 (Z.leb_gt (from + off) to) Hlt); reflexivity.
Qed.

Lemma clz_suffix_foreach (k : nat) {N : Z} (b : mword N)
    (fuel i : nat) (acc : Z) :
  (i + fuel = k + 1)%nat ->
  N = Z.of_nat k + 1 ->
  @foreach_Z_up' Z 0 (Z.of_nat k) 1 (Z.of_nat i) fuel acc
    (fun j r => if @eq_vec 1 (@access_vec_dec N b j) (@mword_of_int 1 1)
                then N - j - 1 else r) =
  clz_suffix k b fuel i acc.
Proof.
  revert i acc. induction fuel as [|f IH]; intros i acc Hcover HN.
  - assert (i = k + 1)%nat by lia. subst i. cbn [clz_suffix].
    apply foreach_Z_up'_stop. lia.
  - cbn [clz_suffix].
    assert (Hi : Z.of_nat i <= Z.of_nat k) by lia.
    rewrite (foreach_Z_up'_unroll _ 0 (Z.of_nat k) 1 (Z.of_nat i) f acc
      (fun j r => if @eq_vec 1 (@access_vec_dec N b j) (@mword_of_int 1 1)
                  then N - j - 1 else r) ltac:(lia)).
    replace (0 + Z.of_nat i) with (Z.of_nat i) by lia.
    replace (Z.of_nat i + 1) with (Z.of_nat (S i)) by lia.
    replace (N - Z.of_nat i - 1)
      with (Z.of_nat k - Z.of_nat i) by lia.
    assert (Hib : 0 <= Z.of_nat i < N).
    { subst N. lia. }
    rewrite (access_bit_gen N b (Z.of_nat i) Hib).
    fold (zbitn b i).
    replace (S i + f)%nat with (i + S f)%nat by lia.
    apply IH; [lia|exact HN].
Qed.

Lemma clz_aux_succ (w : N) (fuel : nat) (b : bv w) (idx : N) :
  @clz_aux w (S fuel) b idx =
    if bv_bit b idx then 0 else 1 + @clz_aux w fuel b (idx - 1)%N.
Proof. reflexivity. Qed.

Lemma clz_aux_down (k : nat) {N : Z} (b : mword N) :
  N = Z.of_nat k + 1 ->
  forall i : nat, (i <= k)%nat ->
    @clz_aux (Z.to_N N) (S i) b (Z.to_N (Z.of_nat i)) +
      (Z.of_nat k - Z.of_nat i) = clz_down k b i.
Proof.
  intros HN i Hi.
  induction i as [|i IH].
  - change (Z.to_N (Z.of_nat 0)) with 0%N.
    change (Z.of_nat 0) with 0.
    cbn [clz_aux clz_down].
    change (bv_bit b 0) with (zbitn b 0).
    destruct (zbitn b 0); lia.
  - rewrite clz_aux_succ.
    change (bv_bit b (Z.to_N (Z.of_nat (S i)))) with (zbitn b (S i)).
    assert (Hidx : (Z.to_N (Z.of_nat (S i)) - 1)%N =
        Z.to_N (Z.of_nat i)).
    { rewrite Nat2Z.inj_succ.
      rewrite Z2N.inj_succ by lia.
      rewrite N.sub_1_r.
      rewrite N.pred_succ. reflexivity. }
    rewrite Hidx.
    rewrite clz_down_step.
    destruct (zbitn b (S i)).
    + lia.
    + replace (1 + @clz_aux (Z.to_N N) (S i) b (Z.to_N (Z.of_nat i)) +
        (Z.of_nat k - Z.of_nat (S i)))
        with (@clz_aux (Z.to_N N) (S i) b (Z.to_N (Z.of_nat i)) +
          (Z.of_nat k - Z.of_nat i)) by lia.
      apply IH. lia.
Qed.

Lemma clz_down_eq_aux (k : nat) (b : mword (Z.of_nat k + 1)) :
  clz_down k b k =
    @clz_aux (Z.to_N (Z.of_nat k + 1)) (S k) b
      (Z.to_N (Z.of_nat k)).
Proof.
  pose proof (clz_aux_down k b eq_refl k (le_n k)) as H.
  rewrite Z.sub_diag, Z.add_0_r in H.
  symmetry. exact H.
Qed.

Lemma count_leading_zeros_eq_gen (k : nat)
    (b : mword (Z.of_nat k + 1)) :
  @count_leading_zeros (Z.of_nat k + 1) b = clz_down k b k.
Proof.
  unfold count_leading_zeros, foreach_Z_up, length_mword.
  replace (Z.of_nat k + 1 - 1) with (Z.of_nat k) by lia.
  assert (Habs : Z.abs_nat (0 - Z.of_nat k) = k).
  { apply Nat2Z.inj.
    rewrite Nat2Z.inj_abs_nat.
    replace (0 - Z.of_nat k) with (- Z.of_nat k) by lia.
    rewrite Z.abs_opp.
    rewrite Z.abs_eq by lia.
    reflexivity. }
  rewrite Habs.
  pose proof (clz_suffix_foreach k b (S k) 0 (Z.of_nat k + 1)
    ltac:(lia) ltac:(reflexivity)) as Hclz.
  change (Z.of_nat 0) with 0 in Hclz.
  rewrite Hclz.
  rewrite (clz_suffix_full k b).
  reflexivity.
Qed.

Lemma count_leading_zeros64_eq (b : word64) :
  @count_leading_zeros 64 b =
    @clz_aux 64 64%nat b 63%N.
Proof.
  change 64 with (Z.of_nat 63 + 1).
  rewrite (count_leading_zeros_eq_gen 63 b).
  rewrite (clz_down_eq_aux 63 b).
  cbn. reflexivity.
Qed.

Lemma count_leading_zeros32_eq (b : word32) :
  @count_leading_zeros 32 b =
    @clz_aux 32 32%nat b 31%N.
Proof.
  change 32 with (Z.of_nat 31 + 1).
  rewrite (count_leading_zeros_eq_gen 31 b).
  rewrite (clz_down_eq_aux 31 b).
  cbn. reflexivity.
Qed.

Lemma subrange64_full (x : word64) :
  @subrange_vec_dec 64 x 63 0 = x.
Proof.
  unfold subrange_vec_dec, to_word_idx.
  rewrite autocast_refl, MachineWord.cast_idx_refl.
  apply bv_eq.
  unfold MachineWord.slice.
  cbn [MachineWord.Z_idx].
  rewrite bv_extract_unsigned, Z.shiftr_0_r, bv_wrap_bv_unsigned.
  reflexivity.
Qed.

Lemma to_bits64_small (z : Z) (Hz : 0 <= z < 2 ^ 64) :
  Sail.to_bits 64 z = Z_to_bv 64 z.
Proof.
  unfold Sail.to_bits, get_slice_int.
  destruct z as [|p|p]; unfold get_slice_int'; cbn.
  - change (@mword_of_int 64 0) with (Z_to_bv 64 0).
    rewrite subrange64_full, autocast_refl.
    reflexivity.
  - change (@mword_of_int 64 (Z.pos p)) with (Z_to_bv 64 (Z.pos p)).
    rewrite subrange64_full, autocast_refl.
    reflexivity.
  - exfalso. lia.
Qed.


(* ------------------------------------------------------------------ *)
(* CTZ                                                                 *)
(* ------------------------------------------------------------------ *)

Lemma ctz_aux_succ (w : N) (fuel : nat) (b : bv w) (idx : N) :
  @ctz_aux w (S fuel) b idx =
    if bv_bit b idx then 0 else 1 + @ctz_aux w fuel b (idx + 1)%N.
Proof. reflexivity. Qed.

Definition zbitn' {n : Z} (b : mword n) (i : nat) : bool :=
  zbit b (Z.of_nat i).

Lemma bv_bit_eq_zbitn' (N : Z) (b : mword N) (i : nat) :
  @bv_bit (Z.to_N N) b (Z.to_N (Z.of_nat i)) = zbitn' b i.
Proof.
  unfold bv_bit, zbitn', zbit.
  rewrite Z2N.id by lia. reflexivity.
Qed.

Lemma access_eq_zbitn' {N : Z} (b : mword N) (i : nat)
    (Hi : Z.of_nat i < N) :
  @eq_vec 1 (@access_vec_dec N b (Z.of_nat i)) (@mword_of_int 1 1) =
    zbitn' b i.
Proof.
  rewrite access_bit_gen by (split; [lia|exact Hi]).
  unfold zbitn', zbit. reflexivity.
Qed.

Lemma access_eq_zbit {N : Z} (b : mword N) (i : Z)
    (Hi0 : 0 <= i) (HiN : i < N) :
  @eq_vec 1 (@access_vec_dec N b i) (@mword_of_int 1 1) = zbit b i.
Proof.
  rewrite access_bit_gen by lia.
  unfold zbit. reflexivity.
Qed.

Fixpoint ctz_acc {N : Z} (b : mword N) (fuel : nat) (i : nat) (acc : Z) : Z :=
  match fuel with
  | O => acc
  | S f => if zbitn' b i then Z.of_nat i else ctz_acc b f (S i) acc
  end.

Lemma ctz_acc_succ {N : Z} (b : mword N) (f : nat) (i : nat) (acc : Z) :
  ctz_acc b (S f) i acc =
    if zbitn' b i then Z.of_nat i else ctz_acc b f (S i) acc.
Proof. reflexivity. Qed.

Lemma ctz_acc_hit {N : Z} (b : mword N) (f : nat) (i : nat) (acc : Z) :
  zbitn' b i = true -> ctz_acc b (S f) i acc = Z.of_nat i.
Proof. intro H. rewrite ctz_acc_succ, H. reflexivity. Qed.

Lemma ctz_acc_miss {N : Z} (b : mword N) (f : nat) (i : nat) (acc : Z) :
  zbitn' b i = false -> ctz_acc b (S f) i acc = ctz_acc b f (S i) acc.
Proof. intro H. rewrite ctz_acc_succ, H. reflexivity. Qed.

Fixpoint ctz_low (k : nat) {N : Z} (b : mword N) (acc : Z) : Z :=
  match k with
  | O => if zbitn' b 0 then 0 else acc
  | S k' => ctz_low k' b (if zbitn' b (S k') then Z.of_nat (S k') else acc)
  end.

Lemma ctz_acc_extend {N : Z} (b : mword N) (fuel i : nat) (acc : Z) :
  ctz_acc b (S fuel) i acc =
    ctz_acc b fuel i
      (if zbitn' b (i + fuel) then Z.of_nat (i + fuel) else acc).
Proof.
  revert i acc. induction fuel as [|f IH]; intros i acc.
  - cbn [ctz_acc].
    replace (i + 0)%nat with i by lia.
    destruct (zbitn' b i); reflexivity.
  - rewrite ctz_acc_succ at 1.
    destruct (zbitn' b i) eqn:Hb.
    + symmetry. apply ctz_acc_hit. exact Hb.
    + rewrite (IH (S i) acc).
      rewrite ctz_acc_miss by exact Hb.
      replace (S i + f)%nat with (i + S f)%nat by lia.
      reflexivity.
Qed.

Lemma ctz_low_eq_acc (k : nat) {N : Z} (b : mword N) (acc : Z) :
  ctz_low k b acc = ctz_acc b (S k) 0 acc.
Proof.
  revert acc. induction k as [|k IH]; intro acc.
  - cbn [ctz_low ctz_acc]. reflexivity.
  - cbn [ctz_low].
    rewrite IH.
    rewrite (ctz_acc_extend b (S k) 0 acc).
    replace (0 + S k)%nat with (S k) by lia.
    reflexivity.
Qed.

Lemma ctz_aux_acc {N : Z} (b : mword N) (fuel i : nat) :
  @ctz_aux (Z.to_N N) fuel b (Z.to_N (Z.of_nat i)) + Z.of_nat i =
    ctz_acc b fuel i (Z.of_nat i + Z.of_nat fuel).
Proof.
  revert i. induction fuel as [|f IH]; intro i.
  - cbn [ctz_aux ctz_acc]. rewrite Z.add_0_r. reflexivity.
  - rewrite ctz_aux_succ.
    rewrite ctz_acc_succ.
    rewrite (bv_bit_eq_zbitn' N b i).
    assert (Hidx : (Z.to_N (Z.of_nat i) + 1)%N =
        Z.to_N (Z.of_nat (S i))).
    { rewrite Nat2Z.inj_succ.
      rewrite Z2N.inj_succ by lia.
      rewrite N.add_1_r. reflexivity. }
    rewrite Hidx.
    destruct (zbitn' b i) eqn:Hb.
    + cbn. lia.
    + cbn.
      replace (Z.of_nat i + Z.of_nat (S f)) with
        (Z.of_nat (S i) + Z.of_nat f) by lia.
      rewrite <- (IH (S i)).
      lia.
Qed.


Lemma ctz_acc_full (k : nat) {N : Z} (b : mword N) :
  ctz_acc b (S k) 0 (Z.of_nat k + 1) =
    @ctz_aux (Z.to_N N) (S k) b 0%N.
Proof.
  pose proof (ctz_aux_acc b (S k) 0) as H.
  change (Z.of_nat 0) with 0 in H.
  rewrite Z.add_0_r in H.
  rewrite Z.add_0_l in H.
  replace (Z.of_nat (S k)) with (Z.of_nat k + 1) in H by lia.
  symmetry. exact H.
Qed.

Lemma foreach_Z_down'_zero (Vars : Type) (from to step off : Z)
    (vars : Vars) (body : Z -> Vars -> Vars) :
  @foreach_Z_down' Vars from to step off 0 vars body = vars.
Proof.
  cbn [foreach_Z_down'].
  destruct (sumbool_of_bool (to <=? from + off)); reflexivity.
Qed.

Lemma foreach_Z_down'_unroll (Vars : Type) (from to step off : Z)
    (n : nat) (vars : Vars) (body : Z -> Vars -> Vars) :
  to <= from + off ->
  @foreach_Z_down' Vars from to step off (S n) vars body =
    @foreach_Z_down' Vars from to step (off - step) n (body (from + off) vars) body.
Proof.
  intro H. cbn [foreach_Z_down'].
  rewrite (Zle_imp_le_bool _ _ H). reflexivity.
Qed.

Lemma foreach_Z_down'_stop (Vars : Type) (from to step off : Z)
    (n : nat) (vars : Vars) (body : Z -> Vars -> Vars) :
  ~ to <= from + off ->
  @foreach_Z_down' Vars from to step off n vars body = vars.
Proof.
  intro H. destruct n.
  - apply foreach_Z_down'_zero.
  - cbn [foreach_Z_down'].
    assert (Hlt : from + off < to) by lia.
    rewrite (proj2 (Z.leb_gt (to) (from + off)) ltac:(lia)).
    reflexivity.
Qed.

Lemma foreach_Z_down'_shift (Vars : Type) (from1 off1 from2 off2 to step : Z)
    (n : nat) (vars : Vars) (body : Z -> Vars -> Vars) :
  from1 + off1 = from2 + off2 ->
  @foreach_Z_down' Vars from1 to step off1 n vars body =
    @foreach_Z_down' Vars from2 to step off2 n vars body.
Proof.
  revert from1 off1 from2 off2 vars.
  induction n as [|n IH]; intros from1 off1 from2 off2 vars Heq.
  - rewrite !foreach_Z_down'_zero. reflexivity.
  - destruct (Z_le_gt_dec to (from1 + off1)) as [Hle | Hgt].
    + assert (Hle2 : to <= from2 + off2) by lia.
      rewrite (foreach_Z_down'_unroll _ from1 to step off1 n vars body Hle).
      rewrite (foreach_Z_down'_unroll _ from2 to step off2 n vars body Hle2).
      rewrite Heq.
      apply IH. lia.
    + assert (Hgt1 : ~ to <= from1 + off1) by lia.
      assert (Hgt2 : ~ to <= from2 + off2) by lia.
      rewrite (foreach_Z_down'_stop _ from1 to step off1 (S n) vars body Hgt1).
      rewrite (foreach_Z_down'_stop _ from2 to step off2 (S n) vars body Hgt2).
      reflexivity.
Qed.

Lemma ctz_low_foreach (k : nat) {N : Z} (b : mword N) (acc : Z) :
  Z.of_nat k < N ->
  @foreach_Z_down' Z (Z.of_nat k) 0 1 0 (S k) acc
    (fun j r => if @eq_vec 1 (@access_vec_dec N b j)
                (@mword_of_int 1 1) then j else r) =
  ctz_low k b acc.
Proof.
  revert acc. induction k as [|k IH]; intros acc Hlt.
  - change (Z.of_nat 0) with 0.
    rewrite (foreach_Z_down'_unroll Z 0 0 1 0 0 acc _ ltac:(lia)).
    rewrite foreach_Z_down'_zero.
    cbn [ctz_low].
    replace (0 + 0) with 0 by lia.
    assert (Hc : @eq_vec 1 (@access_vec_dec N b 0)
        (@mword_of_int 1 1) = zbitn' b 0).
    { rewrite (@access_eq_zbit N b 0 ltac:(lia) ltac:(lia)).
      unfold zbitn', zbit. cbn. reflexivity. }
    rewrite Hc. reflexivity.
  - rewrite (foreach_Z_down'_unroll Z (Z.of_nat (S k)) 0 1 0 (S k) acc _ ltac:(lia)).
    replace (0 - 1) with (-1) by lia.
    replace (Z.of_nat (S k) + 0) with (Z.of_nat (S k)) by lia.
    rewrite (foreach_Z_down'_shift Z (Z.of_nat (S k)) (-1) (Z.of_nat k) 0 0 1
      (S k)
      (if @eq_vec 1 (@access_vec_dec N b (Z.of_nat (S k)))
       (@mword_of_int 1 1) then Z.of_nat (S k) else acc)
      (fun j r => if @eq_vec 1 (@access_vec_dec N b j)
                  (@mword_of_int 1 1) then j else r)) by lia.
    assert (Hltk : Z.of_nat k < N).
    { rewrite Nat2Z.inj_succ in Hlt. lia. }
    rewrite (IH (if @eq_vec 1 (@access_vec_dec N b (Z.of_nat (S k)))
                 (@mword_of_int 1 1) then Z.of_nat (S k) else acc) Hltk).
    cbn [ctz_low].
    rewrite (@access_eq_zbitn' N b (S k) ltac:(lia)).
    reflexivity.
Qed.

Lemma count_trailing_zeros_eq_gen (k : nat)
    (b : mword (Z.of_nat k + 1)) :
  @count_trailing_zeros (Z.of_nat k + 1) b = ctz_low k b (Z.of_nat k + 1).
Proof.
  unfold count_trailing_zeros, foreach_Z_down.
  replace (Z.of_nat k + 1 - 1) with (Z.of_nat k) by lia.
  assert (Habs : Z.abs_nat (Z.of_nat k - 0) = k).
  { rewrite Z.sub_0_r.
    rewrite Zabs2Nat.abs_nat_nonneg by lia.
    rewrite Nat2Z.id. reflexivity. }
  rewrite Habs.
  rewrite (ctz_low_foreach k b (Z.of_nat k + 1) ltac:(lia)).
  reflexivity.
Qed.

Lemma count_trailing_zeros64_eq (b : word64) :
  @count_trailing_zeros 64 b = @ctz_aux 64 64%nat b 0%N.
Proof.
  change 64 with (Z.of_nat 63 + 1).
  rewrite (count_trailing_zeros_eq_gen 63 b).
  rewrite ctz_low_eq_acc.
  exact (ctz_acc_full 63 (N:=64) b).
Qed.

Lemma count_trailing_zeros32_eq (b : word32) :
  @count_trailing_zeros 32 b = @ctz_aux 32 32%nat b 0%N.
Proof.
  change 32 with (Z.of_nat 31 + 1).
  rewrite (count_trailing_zeros_eq_gen 31 b).
  rewrite ctz_low_eq_acc.
  exact (ctz_acc_full 31 (N:=32) b).
Qed.

(* ------------------------------------------------------------------ *)
(* CPOP: the generated count_ones loop                                 *)
(* ------------------------------------------------------------------ *)

Lemma sail_bit_one : ('b"1" : mword 1) = @mword_of_int 1 1.
Proof.
  apply bv_eq. change (bv_unsigned ('b"1") = bv_unsigned (Z_to_bv 1 1)).
  reflexivity.
Qed.

Definition sail_count_ones_body (n : Z) (x : mword n)
    (i : Z) (count : Z) : ST.M Z :=
  if @eq_vec 1 (@access_vec_dec n x i) ('b"1" : mword 1) then
    let new_count := count + 1 in
    ST.Defs.bind
      (ST.Defs.assert_exp' (new_count <=? n) "core/arithmetic.sail:85.28-85.29")
      (fun _ => ST.returnM new_count)
  else ST.returnM count.

Fixpoint cpop_acc {N : Z} (b : mword N) (fuel : nat) (i : Z) (count : Z) : Z :=
  match fuel with
  | O => count
  | S f => cpop_acc b f (i + 1) (count + Z.b2z (zbit b i))
  end.

Lemma sail_count_ones_body_runs (n : Z) (x : mword n) (i : Z) (count : Z)
    (Hi0 : 0 <= i) (Hin : i < n) (Hc0 : 0 <= count) (Hci : count <= i)
    (handle : effect_handler) (s : ST.regstate) :
  exists tr,
    sail_run handle (sail_count_ones_body n x i count) s
      (count + Z.b2z (zbit x i)) s tr.
Proof.
  unfold sail_count_ones_body.
  destruct (@eq_vec 1 (@access_vec_dec n x i) ('b"1" : mword 1)) eqn:Hb.
  - rewrite sail_bit_one in Hb.
    assert (Hbit : zbit x i = true).
    { unfold zbit. rewrite <- (access_bit_gen n x i ltac:(lia)). exact Hb. }
    rewrite Hbit.
    assert (Hle : (count + 1 <=? n) = true).
    { apply Z.leb_le. lia. }
    rewrite Hle.
    cbn [ST.Defs.assert_exp' ST.Defs.bind ST.Interface.iMon_bind
      ST.returnM ST.Defs.returnm].
    cbn. eexists. constructor.
  - rewrite sail_bit_one in Hb.
    assert (Hbit : zbit x i = false).
    { unfold zbit. rewrite <- (access_bit_gen n x i ltac:(lia)). exact Hb. }
    rewrite Hbit.
    change (ST.returnM count) with (@ST.Defs.returnm Z ST.exception count).
    change (Z.b2z false) with 0.
    replace (count + 0) with count by lia.
    eexists. constructor.
Qed.

Lemma b2z_le_one (b : bool) : Z.b2z b <= 1.
Proof. destruct b; cbn; lia. Qed.

Lemma b2z_ge_zero (b : bool) : 0 <= Z.b2z b.
Proof. destruct b; cbn; lia. Qed.

Lemma foreach_ZM_up'_zero (E Vars : Type) (from to step : Z)
    (vars : Vars) (body : Z -> Vars -> ST.Defs.monad E Vars) :
  @ST.Defs.foreach_ZM_up' E Vars from to step 0 vars body = ST.Defs.returnm vars.
Proof.
  cbn [ST.Defs.foreach_ZM_up'].
  destruct (from <=? to); reflexivity.
Qed.

Lemma count_ones_loop_runs (n : Z) (x : mword n) (i : Z) (fuel : nat) (count : Z)
    (Hi0 : 0 <= i) (Hbound : i + Z.of_nat fuel <= n)
    (Hc0 : 0 <= count) (Hci : count <= i)
    (handle : effect_handler) (s : ST.regstate) :
  exists tr,
    sail_run handle
      (ST.Defs.foreach_ZM_up' i (n - 1) 1 fuel count (sail_count_ones_body n x))
      s (cpop_acc x fuel i count) s tr.
Proof.
  revert i count Hi0 Hbound Hc0 Hci.
  induction fuel as [|f IH]; intros i count Hi0 Hbound Hc0 Hci.
  - rewrite foreach_ZM_up'_zero. cbn [cpop_acc].
    change (ST.Defs.returnm count) with (@ST.Defs.returnm Z ST.exception count).
    eexists. constructor.
  - rewrite Nat2Z.inj_succ in Hbound.
    assert (Hin : i < n) by lia.
    assert (Hle : i <= n - 1) by lia.
    rewrite (ST.Defs.unroll_foreach_ZM_up' ST.exception Z i (n - 1) 1 f count
      (sail_count_ones_body n x) ltac:(lia)).
    destruct (sail_count_ones_body_runs n x i count Hi0 Hin Hc0 Hci
      handle s) as [tr1 Hrun1].
    assert (Hc0' : 0 <= count + Z.b2z (zbit x i)).
    { pose proof b2z_ge_zero (zbit x i). lia. }
    assert (Hci' : count + Z.b2z (zbit x i) <= i + 1).
    { pose proof b2z_le_one (zbit x i). lia. }
    assert (Hbound' : (i + 1) + Z.of_nat f <= n) by lia.
    destruct (IH (i + 1) (count + Z.b2z (zbit x i)) ltac:(lia)
      Hbound' Hc0' Hci') as [tr2 Hrun2].
    exists (tr1 ++ tr2)%list.
    eapply sail_run_bind; [exact Hrun1 | exact Hrun2].
Qed.


Lemma count_ones64_runs (x : word64) (handle : effect_handler) (s : ST.regstate) :
  exists tr,
    sail_run handle (@count_ones 64 x) s (@cpop_acc 64 x 64%nat 0 0) s tr.
Proof.
  unfold Sail.count_ones, ST.Defs.foreach_ZM_up.
  change (64 - 1) with 63.
  change (Z.abs_nat (0 - 63)) with 63%nat.
  change (S 63) with 64%nat.
  fold (sail_count_ones_body 64 x).
  exact (count_ones_loop_runs 64 x 0 64%nat 0 ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) handle s).
Qed.

Lemma count_ones32_runs (x : word32) (handle : effect_handler) (s : ST.regstate) :
  exists tr,
    sail_run handle (@count_ones 32 x) s (@cpop_acc 32 x 32%nat 0 0) s tr.
Proof.
  unfold Sail.count_ones, ST.Defs.foreach_ZM_up.
  change (32 - 1) with 31.
  change (Z.abs_nat (0 - 31)) with 31%nat.
  change (S 31) with 32%nat.
  fold (sail_count_ones_body 32 x).
  exact (count_ones_loop_runs 32 x 0 32%nat 0 ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) handle s).
Qed.

Lemma cpop_aux_succ (w : N) (fuel : nat) (b : bv w) (idx : N) :
  @cpop_aux w (S fuel) b idx =
    (if bv_bit b idx then 1 else 0) + @cpop_aux w fuel b (idx + 1)%N.
Proof. reflexivity. Qed.

Lemma cpop_bit_if (N : Z) (b : mword N) (j : nat) :
  (if @bv_bit (Z.to_N N) b (Z.to_N (Z.of_nat j)) then 1 else 0) =
    (if zbit b (Z.of_nat j) then 1 else 0).
Proof.
  pose proof (bv_bit_eq_zbitn' N b j) as H.
  change (zbitn' b j) with (zbit b (Z.of_nat j)) in H.
  destruct (zbit b (Z.of_nat j)) eqn:Hz;
    destruct (@bv_bit (Z.to_N N) b (Z.to_N (Z.of_nat j))) eqn:Hbv;
    try congruence; reflexivity.
Qed.

Lemma cpop_acc_aux_gen (N : Z) (b : mword N) (fuel : nat)
    (j : nat) (count : Z) :
  cpop_acc b fuel (Z.of_nat j) count =
    count + @cpop_aux (Z.to_N N) fuel b (Z.to_N (Z.of_nat j)).
Proof.
  revert j count. induction fuel as [|f IH]; intros j count.
  - cbn [cpop_acc cpop_aux]. lia.
  - rewrite cpop_aux_succ. cbn [cpop_acc].
    assert (Hbit : bv_bit b (Z.to_N (Z.of_nat j)) = zbit b (Z.of_nat j)).
    { change (bv_bit b (Z.to_N (Z.of_nat j)) = zbitn' b j).
      apply bv_bit_eq_zbitn'. }
    assert (Hidx : (Z.to_N (Z.of_nat j) + 1)%N =
        Z.to_N (Z.of_nat (S j))).
    { rewrite Nat2Z.inj_succ.
      rewrite Z2N.inj_succ by lia.
      rewrite N.add_1_r. reflexivity. }
    rewrite Hidx.
    replace (Z.of_nat j + 1) with (Z.of_nat (S j)) by lia.
    rewrite (IH (S j) (count + Z.b2z (zbit b (Z.of_nat j)))).
    rewrite cpop_bit_if.
    destruct (zbit b (Z.of_nat j)); cbn [Z.b2z]; lia.
Qed.

Lemma cpop_acc_full64 (b : word64) :
  @cpop_acc 64 b 64%nat 0 0 = @cpop_aux 64 64%nat b 0%N.
Proof.
  change 64 with (Z.of_nat 63 + 1).
  change 64%nat with (S 63)%nat.
  exact (cpop_acc_aux_gen (Z.of_nat 63 + 1) b (S 63) 0 0).
Qed.

Lemma cpop_acc_full32 (b : word32) :
  @cpop_acc 32 b 32%nat 0 0 = @cpop_aux 32 32%nat b 0%N.
Proof.
  change 32 with (Z.of_nat 31 + 1).
  change 32%nat with (S 31)%nat.
  exact (cpop_acc_aux_gen (Z.of_nat 31 + 1) b (S 31) 0 0).
Qed.


Lemma clz_aux_range (w : N) (fuel : nat) (b : bv w) (idx : N) :
  0 <= @clz_aux w fuel b idx <= Z.of_nat fuel.
Proof.
  revert b idx. induction fuel as [|f IH]; intros b idx; cbn [clz_aux].
  - lia.
  - destruct (bv_bit b idx); [lia|].
    specialize (IH b (idx - 1)%N). lia.
Qed.

Lemma ctz_aux_range (w : N) (fuel : nat) (b : bv w) (idx : N) :
  0 <= @ctz_aux w fuel b idx <= Z.of_nat fuel.
Proof.
  revert b idx. induction fuel as [|f IH]; intros b idx; cbn [ctz_aux].
  - lia.
  - destruct (bv_bit b idx); [lia|].
    specialize (IH b (idx + 1)%N). lia.
Qed.

Lemma cpop_aux_range (w : N) (fuel : nat) (b : bv w) (idx : N) :
  0 <= @cpop_aux w fuel b idx <= Z.of_nat fuel.
Proof.
  revert b idx. induction fuel as [|f IH]; intros b idx; cbn [cpop_aux].
  - lia.
  - destruct (bv_bit b idx); cbn; specialize (IH b (idx + 1)%N); lia.
Qed.

Lemma eval_sail_clz64_eq (b : word64) :
  Sail.to_bits 64 (@count_leading_zeros 64 b) = eval_bitmanip_un BmCLZ b.
Proof.
  rewrite count_leading_zeros64_eq.
  rewrite to_bits64_small.
  - cbn [eval_bitmanip_un]. reflexivity.
  - pose proof clz_aux_range 64 64%nat b 63%N as H. lia.
Qed.

Lemma eval_sail_ctz64_eq (b : word64) :
  Sail.to_bits 64 (@count_trailing_zeros 64 b) = eval_bitmanip_un BmCTZ b.
Proof.
  rewrite count_trailing_zeros64_eq.
  rewrite to_bits64_small.
  - cbn [eval_bitmanip_un]. reflexivity.
  - pose proof ctz_aux_range 64 64%nat b 0%N as H. lia.
Qed.

Lemma eval_sail_clzw_eq (b : word64) :
  Sail.to_bits 64 (@count_leading_zeros 32 (@subrange_vec_dec 64 b 31 0)) =
    eval_bitmanip_un BmCLZW b.
Proof.
  rewrite sail_low32.
  rewrite count_leading_zeros32_eq.
  rewrite to_bits64_small.
  - cbn [eval_bitmanip_un]. reflexivity.
  - pose proof clz_aux_range (32%N) 32%nat (bv_extract 0 32 b) (31%N) as H.
    destruct H as [Hlo Hhi].
    split; [exact Hlo|].
    assert (H32 : Z.of_nat 32 < 2 ^ 64).
    { replace (Z.of_nat 32) with (2 ^ 5) by reflexivity.
      apply Z.pow_lt_mono_r; lia. }
    exact (Z.le_lt_trans _ _ _ Hhi H32).
Qed.

Lemma eval_sail_ctzw_eq (b : word64) :
  Sail.to_bits 64 (@count_trailing_zeros 32 (@subrange_vec_dec 64 b 31 0)) =
    eval_bitmanip_un BmCTZW b.
Proof.
  rewrite sail_low32.
  rewrite count_trailing_zeros32_eq.
  rewrite to_bits64_small.
  - cbn [eval_bitmanip_un]. reflexivity.
  - pose proof ctz_aux_range (32%N) 32%nat (bv_extract 0 32 b) (0%N) as H.
    destruct H as [Hlo Hhi].
    split; [exact Hlo|].
    assert (H32 : Z.of_nat 32 < 2 ^ 64).
    { replace (Z.of_nat 32) with (2 ^ 5) by reflexivity.
      apply Z.pow_lt_mono_r; lia. }
    exact (Z.le_lt_trans _ _ _ Hhi H32).
Qed.

(* ------------------------------------------------------------------ *)
(* Execution bodies: CLZ / CTZ / CLZW / CTZW                           *)
(* ------------------------------------------------------------------ *)

Lemma sail_clz_shape rs1 rd :
  Sail.execute_CLZ (ST.Regidx rs1) (ST.Regidx rd) =
    sail_xunary rs1 rd (fun x => Sail.to_bits 64 (@count_leading_zeros 64 x)).
Proof.
  unfold Sail.execute_CLZ, sail_xunary. reflexivity.
Qed.

Lemma sail_ctz_shape rs1 rd :
  Sail.execute_CTZ (ST.Regidx rs1) (ST.Regidx rd) =
    sail_xunary rs1 rd (fun x => Sail.to_bits 64 (@count_trailing_zeros 64 x)).
Proof.
  unfold Sail.execute_CTZ, sail_xunary. reflexivity.
Qed.

Lemma sail_clzw_shape rs1 rd :
  Sail.execute_CLZW (ST.Regidx rs1) (ST.Regidx rd) =
    sail_xunary rs1 rd
      (fun x => Sail.to_bits 64
        (@count_leading_zeros 32 (@subrange_vec_dec 64 x 31 0))).
Proof.
  unfold Sail.execute_CLZW, sail_xunary. reflexivity.
Qed.

Lemma sail_ctzw_shape rs1 rd :
  Sail.execute_CTZW (ST.Regidx rs1) (ST.Regidx rd) =
    sail_xunary rs1 rd
      (fun x => Sail.to_bits 64
        (@count_trailing_zeros 32 (@subrange_vec_dec 64 x 31 0))).
Proof.
  unfold Sail.execute_CTZW, sail_xunary. reflexivity.
Qed.

Theorem execute_clz_agrees fallback h s rs1 rd :
  R_xregs h s ->
  let v := eval_bitmanip_un BmCLZ (read_xreg h rs1) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_CLZ (ST.Regidx rs1) (ST.Regidx rd))
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR v. rewrite sail_clz_shape. unfold v.
  rewrite <- eval_sail_clz64_eq.
  apply (sail_xunary_agrees fallback h s rs1 rd
    (fun x => Sail.to_bits 64 (@count_leading_zeros 64 x)) HR).
Qed.

Theorem execute_ctz_agrees fallback h s rs1 rd :
  R_xregs h s ->
  let v := eval_bitmanip_un BmCTZ (read_xreg h rs1) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_CTZ (ST.Regidx rs1) (ST.Regidx rd))
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR v. rewrite sail_ctz_shape. unfold v.
  rewrite <- eval_sail_ctz64_eq.
  apply (sail_xunary_agrees fallback h s rs1 rd
    (fun x => Sail.to_bits 64 (@count_trailing_zeros 64 x)) HR).
Qed.

Theorem execute_clzw_agrees fallback h s rs1 rd :
  R_xregs h s ->
  let v := eval_bitmanip_un BmCLZW (read_xreg h rs1) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_CLZW (ST.Regidx rs1) (ST.Regidx rd))
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR v. rewrite sail_clzw_shape. unfold v.
  rewrite <- eval_sail_clzw_eq.
  apply (sail_xunary_agrees fallback h s rs1 rd
    (fun x => Sail.to_bits 64
      (@count_leading_zeros 32 (@subrange_vec_dec 64 x 31 0))) HR).
Qed.

Theorem execute_ctzw_agrees fallback h s rs1 rd :
  R_xregs h s ->
  let v := eval_bitmanip_un BmCTZW (read_xreg h rs1) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_CTZW (ST.Regidx rs1) (ST.Regidx rd))
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR v. rewrite sail_ctzw_shape. unfold v.
  rewrite <- eval_sail_ctzw_eq.
  apply (sail_xunary_agrees fallback h s rs1 rd
    (fun x => Sail.to_bits 64
      (@count_trailing_zeros 32 (@subrange_vec_dec 64 x 31 0))) HR).
Qed.

(* ------------------------------------------------------------------ *)
(* Execution bodies: CPOP / CPOPW (monadic count_ones loop)            *)
(* ------------------------------------------------------------------ *)

Lemma sail_run_bind0 {S A} (handle : effect_handler_on S)
    (m : ST.M unit) (n : ST.M A) s v s1 tr1 r s2 tr2 :
  sail_run handle m s v s1 tr1 ->
  sail_run handle n s1 r s2 tr2 ->
  sail_run handle (ST.Defs.bind0 m n) s r s2 (tr1 ++ tr2).
Proof.
  intros Hm Hn. unfold ST.Defs.bind0.
  eapply sail_run_bind; eassumption.
Qed.

Theorem execute_cpop_agrees fallback h s rs1 rd :
  R_xregs h s ->
  let v := eval_bitmanip_un BmCPOP (read_xreg h rs1) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_CPOP (ST.Regidx rs1) (ST.Regidx rd))
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR v.
  set (x := sail_xread s rs1).
  set (z := @cpop_acc 64 x 64%nat 0 0).
  assert (Hx : read_xreg h rs1 = x) by (subst x; apply HR).
  assert (Hz : Sail.to_bits 64 z = v).
  { subst z v. rewrite cpop_acc_full64. rewrite Hx.
    rewrite to_bits64_small.
    - cbn [eval_bitmanip_un]. reflexivity.
    - pose proof cpop_aux_range (64%N) 64%nat x (0%N) as H.
      destruct H as [Hlo Hhi].
      split; [exact Hlo|].
      assert (H32 : Z.of_nat 64 < 2 ^ 64).
      { replace (Z.of_nat 64) with (2 ^ 6) by reflexivity.
        apply Z.pow_lt_mono_r; lia. }
      exact (Z.le_lt_trans _ _ _ Hhi H32). }
  destruct (sail_rX_bits_runs fallback s rs1) as [tr1 Hr1].
  destruct (count_ones64_runs x (with_registers fallback) s) as [tr2 Hc2].
  destruct (sail_wX_bits_runs fallback s rd (Sail.to_bits 64 z)) as [tr3 Hw3].
  rewrite Hz in Hw3.
  exists (tr1 ++ (tr2 ++ (tr3 ++ [])))%list.
  split; [|now apply R_xregs_write].
  unfold Sail.execute_CPOP.
  eapply sail_run_bind; [exact Hr1|].
  cbn beta. fold x.
  eapply sail_run_bind; [exact Hc2|].
  cbn beta. fold z.
  rewrite Hz.
  eapply sail_run_bind0; [exact Hw3|].
  constructor.
Qed.

Theorem execute_cpopw_agrees fallback h s rs1 rd :
  R_xregs h s ->
  let v := eval_bitmanip_un BmCPOPW (read_xreg h rs1) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_CPOPW (ST.Regidx rs1) (ST.Regidx rd))
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR v.
  set (x := sail_xread s rs1).
  set (w1 := @subrange_vec_dec 64 x 31 0).
  set (z := @cpop_acc 32 w1 32%nat 0 0).
  assert (Hx : read_xreg h rs1 = x) by (subst x; apply HR).
  assert (Hz : Sail.to_bits 64 z = v).
  { subst z v. unfold w1. rewrite cpop_acc_full32.
    rewrite (sail_low32 64 x).
    rewrite Hx.
    rewrite to_bits64_small.
    - cbn [eval_bitmanip_un]. reflexivity.
    - pose proof cpop_aux_range (32%N) 32%nat (bv_extract 0 32 x) (0%N) as H.
      destruct H as [Hlo Hhi].
      split; [exact Hlo|].
      assert (H32 : Z.of_nat 32 < 2 ^ 64).
      { replace (Z.of_nat 32) with (2 ^ 5) by reflexivity.
        apply Z.pow_lt_mono_r; lia. }
      exact (Z.le_lt_trans _ _ _ Hhi H32). }
  destruct (sail_rX_bits_runs fallback s rs1) as [tr1 Hr1].
  destruct (count_ones32_runs w1 (with_registers fallback) s) as [tr2 Hc2].
  destruct (sail_wX_bits_runs fallback s rd (Sail.to_bits 64 z)) as [tr3 Hw3].
  rewrite Hz in Hw3.
  exists (tr1 ++ (tr2 ++ (tr3 ++ [])))%list.
  split; [|now apply R_xregs_write].
  unfold Sail.execute_CPOPW.
  eapply sail_run_bind; [exact Hr1|].
  cbn beta. fold x.
  change (Sail.count_ones (@subrange_vec_dec 64 x 31 0)) with
    (Sail.count_ones w1).
  eapply sail_run_bind; [exact Hc2|].
  cbn beta. fold z.
  rewrite Hz.
  eapply sail_run_bind0; [exact Hw3|].
  constructor.
Qed.

(* ------------------------------------------------------------------ *)
(* Execution bodies: REV8 / ORCB                                       *)
(* ------------------------------------------------------------------ *)

Definition eval_sail_orcb (rs1_val : word64) : word64 :=
  let result' : word64 := Sail.zeros' 64 in
  let result' : mword 64 :=
    let loop_i_lower := 0 in
    let loop_i_upper := Z.sub Sail.xlen 8 in
    foreach_Z_up loop_i_lower loop_i_upper 8 result'
      (fun i result' =>
        @update_subrange_vec_dec 64 result' (Z.add i 7) i
          (if eq_vec
               (@subrange_vec_dec 64 rs1_val (Z.add i 7) i)
               (@Sail.zeros' (Z.add (Z.sub (Z.add i 7) i) 1)) then
             autocast (T := mword) (Ox"00")
           else
             autocast (T := mword) (Ox"FF"))) in
  result'.

Lemma sail_rev8_shape rs1 rd :
  Sail.execute_REV8 (ST.Regidx rs1) (ST.Regidx rd) =
    sail_xunary rs1 rd (fun x => @Sail.rev8 64 x).
Proof.
  unfold Sail.execute_REV8, sail_xunary. reflexivity.
Qed.

Lemma sail_orcb_shape rs1 rd :
  Sail.execute_ORCB (ST.Regidx rs1) (ST.Regidx rd) =
    sail_xunary rs1 rd eval_sail_orcb.
Proof.
  unfold Sail.execute_ORCB, eval_sail_orcb, sail_xunary. reflexivity.
Qed.

Lemma bv_extract_concat_low (m n1 n2 s l : N) (b1 : bv n1) (b2 : bv n2)
    (Hm : m = (n1 + n2)%N) (Hs : (s + l <= n2)%N) :
  bv_extract s l (bv_concat m b1 b2) = bv_extract s l b2.
Proof.
  apply bv_eq.
  rewrite !bv_extract_unsigned.
  apply Z.bits_inj_iff'. intros i Hi.
  rewrite !bv_wrap_spec by lia.
  destruct (Z_lt_ge_dec i (Z.of_N l)) as [Hil | Hil].
  - assert (Hb1 : bool_decide (i < Z.of_N l) = true).
    { apply bool_decide_eq_true_2. exact Hil. }
    rewrite Hb1. cbn [andb].
    rewrite !Z.shiftr_spec by lia.
    rewrite (bv_concat_unsigned m n2 b1 b2 Hm).
    rewrite Z.lor_spec.
    assert (Hk : i + Z.of_N s < Z.of_N n2).
    { pose proof (proj1 (N2Z.inj_le _ _) Hs) as Hle.
      rewrite N2Z.inj_add in Hle. lia. }
    rewrite (Z.shiftl_spec_low (bv_unsigned b1) (Z.of_N n2)
      (i + Z.of_N s) ltac:(lia)).
    rewrite orb_false_l.
    reflexivity.
  - assert (Hb1 : bool_decide (i < Z.of_N l) = false).
    { apply bool_decide_eq_false_2. lia. }
    rewrite Hb1. reflexivity.
Qed.

Lemma bv_extract_extract (s l o m n : N) (v : bv n)
    (Hsm : (s + l <= m)%N) (Hon : (o + s + l <= n)%N) :
  bv_extract s l (bv_extract o m v) = bv_extract (o + s) l v.
Proof.
  apply bv_eq.
  rewrite !bv_extract_unsigned.
  apply Z.bits_inj_iff'. intros i Hi.
  rewrite !bv_wrap_spec by lia.
  destruct (Z_lt_ge_dec i (Z.of_N l)) as [Hil | Hil].
  - assert (Hb1 : bool_decide (i < Z.of_N l) = true).
    { apply bool_decide_eq_true_2. exact Hil. }
    rewrite Hb1. cbn [andb].
    rewrite !Z.shiftr_spec by lia.
    assert (Him : i + Z.of_N s < Z.of_N m).
    { pose proof (proj1 (N2Z.inj_le _ _) Hsm) as Hle.
      rewrite N2Z.inj_add in Hle. lia. }
    assert (Hin : i + (Z.of_N o + Z.of_N s) < Z.of_N n).
    { pose proof (proj1 (N2Z.inj_le _ _) Hon) as Hle.
      repeat rewrite N2Z.inj_add in Hle. lia. }
    rewrite (bv_wrap_spec m (bv_unsigned v ≫ Z.of_N o) (i + Z.of_N s) ltac:(lia)).
    assert (Hb2 : bool_decide (i + Z.of_N s < Z.of_N m) = true).
    { apply bool_decide_eq_true_2. exact Him. }
    rewrite Hb2. cbn [andb].
    rewrite Z.shiftr_spec by lia.
    rewrite N2Z.inj_add.
    replace (i + Z.of_N s + Z.of_N o) with (i + (Z.of_N o + Z.of_N s)) by lia.
    reflexivity.
  - assert (Hb1 : bool_decide (i < Z.of_N l) = false).
    { apply bool_decide_eq_false_2. lia. }
    rewrite Hb1. reflexivity.
Qed.

Lemma bv_extract_0_self (n : N) (b : bv n) : bv_extract 0 n b = b.
Proof.
  apply bv_eq. rewrite bv_extract_unsigned, Z.shiftr_0_r,
    bv_wrap_bv_unsigned. reflexivity.
Qed.

Lemma update_slice_byte_same (v : bv 64) (k j : N) (w : bv 8)
    (Hk : (k < 8)%N) (Hj : (j < 8)%N) :
  bv_extract (8 * j)%N 8 (MachineWord.update_slice v (8 * k)%N w) =
    if (j =? k)%N then w else bv_extract (8 * j)%N 8 v.
Proof.
  unfold MachineWord.update_slice, MachineWord.slice.
  set (t := (8 * k)%N).
  set (s := (8 * j)%N).
  assert (Ht8 : (t + 8 <= 64)%N) by (subst t; nia).
  assert (Hs8 : (s + 8 <= 64)%N) by (subst s; nia).
  destruct (j <=? k)%N eqn:Hjk.
  - apply N.leb_le in Hjk.
    assert (Hst : (s <= t)%N) by (subst s t; nia).
    rewrite (bv_extract_concat_low 64 (64 - 8 - t) (t + 8) s 8 _ _
      ltac:(nia) ltac:(nia)).
    destruct (N.eq_dec j k) as [-> | Hne].
    + rewrite N.eqb_refl.
      replace s with t by (subst s; nia).
      rewrite (tactics.bv_extract_concat_later (t + 8) 8 t t 8 w
        (bv_extract 0 t v) ltac:(nia) ltac:(nia)).
      replace (t - t)%N with 0%N by nia.
      apply bv_extract_0_self.
    + rewrite (proj2 (N.eqb_neq _ _) Hne).
      assert (Hst8 : (s + 8 <= t)%N) by (subst s t; nia).
      rewrite (bv_extract_concat_low (t + 8) 8 t s 8 w
        (bv_extract 0 t v) ltac:(nia) ltac:(nia)).
      rewrite (bv_extract_extract s 8 0 t 64 v ltac:(nia) ltac:(nia)).
      rewrite N.add_0_l. reflexivity.
  - apply N.leb_gt in Hjk.
    assert (Hts : (t + 8 <= s)%N) by (subst s t; nia).
    rewrite (tactics.bv_extract_concat_later 64 (64 - 8 - t) (t + 8) s 8 _ _
      Hts ltac:(nia)).
    assert (Hne : j <> k) by
      (intro H; rewrite H in Hjk; exact (N.lt_irrefl k Hjk)).
    rewrite (proj2 (N.eqb_neq _ _) Hne).
    rewrite (bv_extract_extract (s - (t + 8)) 8 (t + 8) (64 - 8 - t) 64 v
      ltac:(nia) ltac:(nia)).
    replace (t + 8 + (s - (t + 8)))%N with s by (subst s t; nia).
    reflexivity.
Qed.

Lemma list_lookup_nth_error {A : Type} (l : list A) (i : nat) :
  (l !! i) = nth_error l i.
Proof.
  revert l. induction i as [|i IH]; intros [|x xs]; cbn; try reflexivity;
    apply IH.
Qed.

Lemma bv_to_little_endian_bytes64 (x : bv 64) :
  bv_to_little_endian 8 8 (bv_unsigned x) =
    map (fun k : nat => bv_extract (N.of_nat (8 * k))%N 8 x) (seq 0 8).
Proof.
  apply nth_error_ext. intro i.
  destruct (Nat.lt_ge_cases i 8) as [Hi | Hi].
  - assert (Hltb : (i <? 8)%nat = true) by (apply Nat.ltb_lt; exact Hi).
    rewrite nth_error_map, nth_error_seq, Hltb.
    cbn.
    rewrite <- list_lookup_nth_error.
    apply (proj2 (bv_to_little_endian_lookup_Some 8 8 (bv_unsigned x) i
      (bv_extract (N.of_nat (8 * i))%N 8 x) ltac:(lia))).
    split; [lia|].
    apply bv_eq.
    rewrite bv_extract_unsigned, Z_to_bv_unsigned, nat_N_Z.
    rewrite Nat2Z.inj_mul.
    replace (Z.of_N 8) with 8 by reflexivity.
    assert (Harg : Z.of_nat 8 * Z.of_nat i = Z.of_nat i * 8).
    { replace (Z.of_nat 8) with 8 by reflexivity. ring. }
    rewrite Harg. reflexivity.
  - assert (Hltb : (i <? 8)%nat = false) by (apply Nat.ltb_ge; exact Hi).
    rewrite nth_error_map, nth_error_seq, Hltb.
    destruct (nth_error (bv_to_little_endian 8 8 (bv_unsigned x)) i) eqn:Hnth.
    + assert (Hsome : nth_error (bv_to_little_endian 8 8 (bv_unsigned x)) i <> None).
      { rewrite Hnth. discriminate. }
      apply nth_error_Some in Hsome.
      rewrite length_bv_to_little_endian in Hsome by lia.
      cbn in Hsome. lia.
    + reflexivity.
Qed.

Lemma bv64_eq_of_bytes (x y : bv 64) :
  (forall k : nat, (k < 8)%nat ->
    bv_extract (N.of_nat (8 * k))%N 8 x =
    bv_extract (N.of_nat (8 * k))%N 8 y) -> x = y.
Proof.
  intro H.
  assert (Hlist :
    bv_to_little_endian 8 8 (bv_unsigned x) =
    bv_to_little_endian 8 8 (bv_unsigned y)).
  { rewrite !bv_to_little_endian_bytes64.
    apply map_ext_in. intros i Hi.
    apply H.
    apply in_seq in Hi. lia. }
  pose proof (Z_to_bv_little_endian_to_bv_to_little_endian 64 8 8 x ltac:(lia) eq_refl) as Hx.
  pose proof (Z_to_bv_little_endian_to_bv_to_little_endian 64 8 8 y ltac:(lia) eq_refl) as Hy.
  rewrite <- Hx, <- Hy.
  f_equal. rewrite Hlist. reflexivity.
Qed.

Lemma extract_byte_bits (x : bv 64) (k : N) (i : Z) (Hi : 0 <= i < 8) :
  Z.testbit (bv_unsigned (bv_extract (8 * k)%N 8 x)) i =
  Z.testbit (bv_unsigned x) (i + Z.of_N (8 * k)%N).
Proof.
  rewrite bv_extract_unsigned, bv_wrap_spec by lia.
  rewrite bool_decide_eq_true_2 by (change (i < 8); lia).
  cbn [andb]. now rewrite Z.shiftr_spec by lia.
Qed.

Lemma word64_lor_bit (x y : bv 64) (i : Z) :
  Z.testbit (bv_unsigned (bv_or x y)) i =
  (Z.testbit (bv_unsigned x) i || Z.testbit (bv_unsigned y) i)%bool.
Proof. rewrite bv_or_unsigned, Z.lor_spec. reflexivity. Qed.

Definition place_byte (k : N) (b : bv 8) : word64 :=
  bv_shiftl (zext64 b) (Z_to_bv 64 (Z.of_N (8 * k)%N)).

Lemma place_byte_bit (b : bv 8) (k j : N) (i : Z)
    (Hk : (k < 8)%N) (Hj : (j < 8)%N) (Hi : 0 <= i < 8) :
  Z.testbit (bv_unsigned (place_byte k b)) (i + Z.of_N (8 * j)%N) =
  if (j =? k)%N then Z.testbit (bv_unsigned b) i else false.
Proof.
  pose proof (proj1 (N2Z.inj_lt _ _) Hk) as Hkz.
  pose proof (proj1 (N2Z.inj_lt _ _) Hj) as Hjz.
  change (Z.of_N k < 8) in Hkz.
  change (Z.of_N j < 8) in Hjz.
  unfold place_byte, zext64.
  rewrite bv_shiftl_unsigned, Z_to_bv_small by (rewrite N2Z.inj_mul; change (0 <= 8 * Z.of_N k < 18446744073709551616); lia).
  rewrite bv_zero_extend_unsigned' by reflexivity.
  rewrite bv_wrap_spec by lia.
  rewrite bool_decide_eq_true_2 by (rewrite N2Z.inj_mul; change (i + 8 * Z.of_N j < 64); lia).
  cbn [andb].
  repeat rewrite N2Z.inj_mul.
  rewrite bv_wrap_small by (pose proof (bv_unsigned_in_range 8 b) as Hb; change (0 <= bv_unsigned b < 256) in Hb; change (0 <= bv_unsigned b < 18446744073709551616); lia).
  change (Z.testbit (Z.shiftl (bv_unsigned b) (8 * Z.of_N k))
    (i + 8 * Z.of_N j) = if (j =? k)%N then Z.testbit (bv_unsigned b) i else false).
  destruct (N.compare_spec j k) as [-> | Hlt | Hgt].
  - rewrite N.eqb_refl, Z.shiftl_spec by lia.
    replace (i + 8 * Z.of_N k - 8 * Z.of_N k) with i by lia.
    reflexivity.
  - rewrite (proj2 (N.eqb_neq j k) ltac:(lia)).
    apply N2Z.inj_lt in Hlt.
    apply Z.shiftl_spec_low. lia.
  - rewrite (proj2 (N.eqb_neq j k) ltac:(lia)).
    apply N2Z.inj_lt in Hgt.
    rewrite Z.shiftl_spec by lia.
    pose proof (bv_unsigned_in_range 8 b) as Hb.
    change (0 <= bv_unsigned b < 256) in Hb.
    destruct (Z.eq_dec (bv_unsigned b) 0) as [Hz|Hz]; [rewrite Hz; apply Z.bits_0|].
    apply Z.bits_above_log2; [lia|].
    assert (Z.log2 (bv_unsigned b) < 8) by (apply Z.log2_lt_pow2; lia). lia.
Qed.

(* Byte indices range over the eight lanes of an RV64 word. *)
Local Ltac destruct_byte_index j n :=
  lazymatch n with
  | O => lia
  | S ?rest => destruct j as [|j]; [|destruct_byte_index j rest]
  end.

Lemma eval_rev8_byte (x : word64) (j : nat) (Hj : (j < 8)%nat) :
  bv_extract (N.of_nat (8 * j)) 8 (eval_rev8 x) =
  bv_extract (N.of_nat (8 * (7 - j))) 8 x.
Proof.
  apply bv_eq. apply Z.bits_inj_iff'. intros i Hi.
  destruct (Z_lt_ge_dec i 8) as [Hlo|Hhi].
  - assert (Hib : 0 <= i < 8) by lia.
    replace (N.of_nat (8 * j)) with (8 * N.of_nat j)%N by (rewrite Nat2N.inj_mul; reflexivity).
    rewrite extract_byte_bits by exact Hib.
    unfold eval_rev8.
    repeat rewrite word64_lor_bit.
    repeat match goal with
    | |- context [Z.testbit (bv_unsigned (bv_shiftl (zext64 ?b) (Z_to_bv 64 ?s))) _] =>
      let k := eval compute in (Z.to_N (s / 8)) in
      change (bv_shiftl (zext64 b) (Z_to_bv 64 s)) with (place_byte k b);
      rewrite place_byte_bit by (try exact Hib; try reflexivity; lia)
    end.
    destruct_byte_index j 8%nat; cbn beta; repeat rewrite orb_false_r; reflexivity.
  - rewrite !bv_extract_unsigned, !bv_wrap_spec by lia.
    rewrite bool_decide_eq_false_2 by (change (~ i < 8); lia).
    reflexivity.
Qed.

Definition orcb_byte (b : bv 8) : bv 8 :=
  if bool_decide (bv_unsigned b = 0) then Z_to_bv 8 0 else Z_to_bv 8 255.

Lemma place_orcb_byte (k : N) (b : bv 8) (Hk : (k < 8)%N) :
  (if bool_decide (bv_unsigned b = 0) then Z_to_bv 64 0
   else bv_shiftl (Z_to_bv 64 255) (Z_to_bv 64 (Z.of_N (k * 8)%N))) =
  place_byte k (orcb_byte b).
Proof.
  unfold orcb_byte.
  assert (Hnat : (N.to_nat k < 8)%nat) by lia.
  rewrite <- (N2Nat.id k).
  set (j := N.to_nat k) in *; clearbody j.
  destruct (bool_decide (bv_unsigned b = 0)); destruct_byte_index j 8%nat; reflexivity.
Qed.

Lemma eval_orcb_byte (x : word64) (j : nat) (Hj : (j < 8)%nat) :
  bv_extract (N.of_nat (8 * j)) 8 (eval_orcb x) =
  orcb_byte (bv_extract (N.of_nat (8 * j)) 8 x).
Proof.
  apply bv_eq. apply Z.bits_inj_iff'. intros i Hi.
  destruct (Z_lt_ge_dec i 8) as [Hlo|Hhi].
  - assert (Hib : 0 <= i < 8) by lia.
    replace (N.of_nat (8 * j)) with (8 * N.of_nat j)%N by (rewrite Nat2N.inj_mul; reflexivity).
    rewrite extract_byte_bits by exact Hib.
    unfold eval_orcb.
    repeat rewrite place_orcb_byte by reflexivity.
    repeat rewrite word64_lor_bit.
    repeat rewrite place_byte_bit by (try exact Hib; try reflexivity; lia).
    destruct_byte_index j 8%nat; cbn beta; repeat rewrite orb_false_r; reflexivity.
  - rewrite bv_extract_unsigned, bv_wrap_spec by lia.
    rewrite bool_decide_eq_false_2 by (change (~ i < 8); lia).
    unfold orcb_byte. destruct (bool_decide _);
      rewrite Z_to_bv_unsigned, bv_wrap_spec by lia;
      rewrite bool_decide_eq_false_2 by (change (~ i < 8); lia);
      reflexivity.
Qed.

Lemma sail_zero_byte_test (b : bv 8) :
  @eq_vec 8 b (Sail.zeros' 8) = bool_decide (bv_unsigned b = 0).
Proof.
  destruct (@eq_vec 8 b (Sail.zeros' 8)) eqn:Heq.
  - apply eq_vec_true_iff in Heq. subst b. reflexivity.
  - symmetry. apply bool_decide_eq_false_2.
    intro H. apply eq_vec_false_iff in Heq. apply Heq.
    apply bv_eq. exact H.
Qed.

Local Ltac normalize_byte_slices :=
  repeat match goal with
  | |- context [MachineWord.Z_idx ?index] =>
      let offset := eval vm_compute in (MachineWord.Z_idx index) in
      change (MachineWord.Z_idx index) with offset
  end;
  unfold MachineWord.slice.

Local Ltac observe_byte_updates j :=
  repeat match goal with
  | |- context [bv_extract (8 * N.of_nat j)%N 8
          (@MachineWord.update_slice ?width ?len ?out ?offset ?byte)] =>
      let k := eval vm_compute in (offset / 8)%N in
      change (@MachineWord.update_slice width len out offset byte) with
        (@MachineWord.update_slice 64 8 out (8 * k)%N byte);
      rewrite (update_slice_byte_same out k (N.of_nat j) byte)
        by (try reflexivity; lia)
  end.

Lemma rev8_sail_eval (x : word64) :
  @Sail.rev8 64 x = eval_rev8 x.
Proof.
  apply bv64_eq_of_bytes. intros j Hj.
  rewrite eval_rev8_byte by exact Hj.
  unfold Sail.rev8, foreach_Z_up.
  change (Z.abs_nat (0 - (64 - 8))) with 56%nat.
  do 8 (rewrite foreach_Z_up'_unroll by lia).
  rewrite foreach_Z_up'_stop by lia.
  replace (N.of_nat (8 * j)) with (8 * N.of_nat j)%N by (rewrite Nat2N.inj_mul; reflexivity).
  unfold update_subrange_vec_dec, subrange_vec_dec.
  repeat rewrite autocast_refl.
  unfold to_word_idx.
  repeat rewrite MachineWord.cast_idx_refl.
  normalize_byte_slices.
  observe_byte_updates j.
  destruct_byte_index j 8%nat; reflexivity.
Qed.

Lemma orcb_sail_eval (x : word64) :
  eval_sail_orcb x = eval_orcb x.
Proof.
  apply bv64_eq_of_bytes. intros j Hj.
  rewrite eval_orcb_byte by exact Hj.
  unfold eval_sail_orcb, foreach_Z_up, Sail.xlen.
  change (Z.abs_nat (0 - (64 - 8))) with 56%nat.
  do 8 (rewrite foreach_Z_up'_unroll by lia).
  rewrite foreach_Z_up'_stop by lia.
  replace (N.of_nat (8 * j)) with (8 * N.of_nat j)%N by (rewrite Nat2N.inj_mul; reflexivity).
  unfold update_subrange_vec_dec, subrange_vec_dec.
  repeat rewrite autocast_refl.
  unfold to_word_idx.
  repeat rewrite MachineWord.cast_idx_refl.
  normalize_byte_slices.
  repeat rewrite sail_zero_byte_test.
  observe_byte_updates j.
  destruct_byte_index j 8%nat; reflexivity.
Qed.

Theorem execute_rev8_agrees fallback h s rs1 rd :
  R_xregs h s ->
  let v := eval_rev8 (read_xreg h rs1) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_REV8 (ST.Regidx rs1) (ST.Regidx rd))
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR v. rewrite sail_rev8_shape. unfold v.
  rewrite <- rev8_sail_eval.
  apply (sail_xunary_agrees fallback h s rs1 rd
    (fun x => @Sail.rev8 64 x) HR).
Qed.

Theorem execute_orcb_agrees fallback h s rs1 rd :
  R_xregs h s ->
  let v := eval_orcb (read_xreg h rs1) in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_ORCB (ST.Regidx rs1) (ST.Regidx rd))
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR v. rewrite sail_orcb_shape. unfold v.
  rewrite <- orcb_sail_eval.
  apply (sail_xunary_agrees fallback h s rs1 rd eval_sail_orcb HR).
Qed.
