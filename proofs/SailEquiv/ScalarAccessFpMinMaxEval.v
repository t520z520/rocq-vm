(** * Source and generated FMIN/FMAX selection using the exact bit-level ordering *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge
  FloatEquiv_CmpClass FloatEquiv_MinMax ScalarAccessFpMinMaxOrder ScalarAccessFpMinMaxPureOrder.

Open Scope Z_scope.

Local Lemma sail_minmax_S_nan (x : word32) :
  Sail.f_is_NaN_S x = f32_is_nan x.
Proof.
  unfold Sail.f_is_NaN_S, f32_is_nan, f32_exp, f32_frac.
  rewrite sail_fsplit_S_fields.
  change ((@Sail.is_all_ones 8 (bv_extract 23 8 x) &&
    negb (@Sail.is_all_zeros 23 (bv_extract 0 23 x)))%bool =
    bool_decide (bv_unsigned (bv_extract 23 8 x) = 0xFF /\
      bv_unsigned (bv_extract 0 23 x) <> 0)).
  rewrite is_all_ones8, is_all_zeros23, bool_decide_and, bool_decide_not. reflexivity.
Qed.

Local Lemma sail_minmax_S_snan (x : word32) :
  Sail.f_is_SNaN_S x = f32_is_snan x.
Proof.
  unfold Sail.f_is_SNaN_S, f32_is_snan.
  rewrite <- sail_minmax_S_nan.
  unfold Sail.f_is_NaN_S. rewrite sail_fsplit_S_fields.
  change ((@Sail.is_all_ones 8 (bv_extract 23 8 x) &&
    (@Sail.is_highest_zero 23 (bv_extract 0 23 x) &&
     negb (@Sail.is_all_zeros 23 (bv_extract 0 23 x))))%bool =
    (@Sail.is_all_ones 8 (bv_extract 23 8 x) &&
     negb (@Sail.is_all_zeros 23 (bv_extract 0 23 x)) && negb (bv_bit x 22))%bool).
  rewrite is_highest_zero23, bv_bit_extract0_23_22.
  change ((@Sail.is_all_ones 8 (bv_extract 23 8 x) &&
    (negb (bv_bit x 22) && negb (@Sail.is_all_zeros 23 (bv_extract 0 23 x))))%bool =
    (@Sail.is_all_ones 8 (bv_extract 23 8 x) &&
      negb (@Sail.is_all_zeros 23 (bv_extract 0 23 x)) && negb (bv_bit x 22))%bool).
  destruct (bv_bit x 22), (@Sail.is_all_ones 8 (bv_extract 23 8 x)),
    (@Sail.is_all_zeros 23 (bv_extract 0 23 x)); reflexivity.
Qed.

Local Lemma sail_fle_S_flags (x y : word32) :
  snd (Sail.fle_S x y true) =
    (if f32_is_snan x || f32_is_snan y then fflag_NV else fflag_NONE)%bool.
Proof.
  unfold Sail.fle_S. destruct (Sail.fsplit_S x) as [[sx ex] mx];
    destruct (Sail.fsplit_S y) as [[sy ey] my].
  cbn beta iota zeta. cbn [snd]. rewrite !sail_minmax_S_snan.
  destruct (f32_is_snan x), (f32_is_snan y); apply bv_eq; vm_compute; reflexivity.
Qed.

Theorem sail_fp_minmax_S_ordered_inputs (op : FpMinMaxOp) (x y : word32) :
  (f32_is_nan x || f32_is_nan y)%bool = false ->
  (f32_is_zero x && f32_is_zero y)%bool = false ->
  fp_sail_min_S op x y =
    (match op with FpMIN => eval_fmin32 x y | FpMAX => eval_fmax32 x y end).
Proof.
  intros Hnan Hzero.
  apply orb_false_iff in Hnan as [Hnx Hny].
  destruct (sail_fle_S_zero_cases x) as [Hxneg Hxpos].
  destruct (sail_fle_S_zero_cases y) as [Hyneg Hypos].
  destruct op; unfold fp_sail_min_S, eval_fmin32, eval_fmax32.
  all: rewrite (surjective_pairing (Sail.fle_S x y true))
       || rewrite (surjective_pairing (Sail.fle_S y x true)).
  all: cbn beta iota zeta.
  all: rewrite !sail_minmax_S_nan, Hnx, Hny, Hxneg, Hxpos, Hyneg, Hypos, Hzero;
    cbn [andb].
  all: assert (Hzx : (f32_sign x && f32_is_zero x && (negb (f32_sign y) && f32_is_zero y))%bool = false)
      by (apply andb_false_iff in Hzero as [Hz|Hz]; rewrite Hz; now repeat rewrite andb_false_r);
    assert (Hzy : (f32_sign y && f32_is_zero y && (negb (f32_sign x) && f32_is_zero x))%bool = false)
      by (apply andb_false_iff in Hzero as [Hz|Hz]; rewrite Hz; now repeat rewrite andb_false_r).
  all: rewrite Hzx, Hzy, sail_fle_S_flags; rewrite ?(orb_comm (f32_is_snan y)).
  all: unfold f32_minmax_ordered_le.
  - now rewrite (sail_fle_S_ordered_bits x y Hzero).
  - assert (Hrev : (f32_is_zero y && f32_is_zero x)%bool = false)
      by now rewrite andb_comm.
    now rewrite (sail_fle_S_ordered_bits y x Hrev).
Qed.

Local Lemma sail_minmax_D_nan (x : word64) :
  Sail.f_is_NaN_D x = f64_is_nan x.
Proof.
  unfold Sail.f_is_NaN_D, f64_is_nan, f64_exp, f64_frac.
  rewrite sail_fsplit_D_fields.
  change ((@Sail.is_all_ones 11 (bv_extract 52 11 x) &&
    negb (@Sail.is_all_zeros 52 (bv_extract 0 52 x)))%bool =
    bool_decide (bv_unsigned (bv_extract 52 11 x) = 0x7FF /\
      bv_unsigned (bv_extract 0 52 x) <> 0)).
  rewrite is_all_ones11, is_all_zeros52, bool_decide_and, bool_decide_not. reflexivity.
Qed.

Local Lemma sail_minmax_D_snan (x : word64) :
  Sail.f_is_SNaN_D x = f64_is_snan x.
Proof.
  unfold Sail.f_is_SNaN_D, f64_is_snan.
  rewrite <- sail_minmax_D_nan.
  unfold Sail.f_is_NaN_D. rewrite sail_fsplit_D_fields.
  change ((@Sail.is_all_ones 11 (bv_extract 52 11 x) &&
    (@Sail.is_highest_zero 52 (bv_extract 0 52 x) &&
     negb (@Sail.is_all_zeros 52 (bv_extract 0 52 x))))%bool =
    (@Sail.is_all_ones 11 (bv_extract 52 11 x) &&
     negb (@Sail.is_all_zeros 52 (bv_extract 0 52 x)) && negb (bv_bit x 51))%bool).
  rewrite is_highest_zero52, bv_bit_extract0_52_51.
  change ((@Sail.is_all_ones 11 (bv_extract 52 11 x) &&
    (negb (bv_bit x 51) && negb (@Sail.is_all_zeros 52 (bv_extract 0 52 x))))%bool =
    (@Sail.is_all_ones 11 (bv_extract 52 11 x) &&
      negb (@Sail.is_all_zeros 52 (bv_extract 0 52 x)) && negb (bv_bit x 51))%bool).
  destruct (bv_bit x 51), (@Sail.is_all_ones 11 (bv_extract 52 11 x)),
    (@Sail.is_all_zeros 52 (bv_extract 0 52 x)); reflexivity.
Qed.

Local Lemma sail_fle_D_flags (x y : word64) :
  snd (Sail.fle_D x y true) =
    (if f64_is_snan x || f64_is_snan y then fflag_NV else fflag_NONE)%bool.
Proof.
  unfold Sail.fle_D. destruct (Sail.fsplit_D x) as [[sx ex] mx];
    destruct (Sail.fsplit_D y) as [[sy ey] my].
  cbn beta iota zeta. cbn [snd]. rewrite !sail_minmax_D_snan.
  destruct (f64_is_snan x), (f64_is_snan y); apply bv_eq; vm_compute; reflexivity.
Qed.

Theorem sail_fp_minmax_D_ordered_inputs (op : FpMinMaxOp) (x y : word64) :
  (f64_is_nan x || f64_is_nan y)%bool = false ->
  (f64_is_zero x && f64_is_zero y)%bool = false ->
  fp_sail_min_D op x y =
    (match op with FpMIN => eval_fmin64 x y | FpMAX => eval_fmax64 x y end).
Proof.
  intros Hnan Hzero.
  apply orb_false_iff in Hnan as [Hnx Hny].
  destruct (sail_fle_D_zero_cases x) as [Hxneg Hxpos].
  destruct (sail_fle_D_zero_cases y) as [Hyneg Hypos].
  destruct op; unfold fp_sail_min_D, eval_fmin64, eval_fmax64.
  all: rewrite (surjective_pairing (Sail.fle_D x y true))
       || rewrite (surjective_pairing (Sail.fle_D y x true)).
  all: cbn beta iota zeta.
  all: rewrite !sail_minmax_D_nan, Hnx, Hny, Hxneg, Hxpos, Hyneg, Hypos, Hzero;
    cbn [andb].
  all: assert (Hzx : (f64_sign x && f64_is_zero x && (negb (f64_sign y) && f64_is_zero y))%bool = false)
      by (apply andb_false_iff in Hzero as [Hz|Hz]; rewrite Hz; now repeat rewrite andb_false_r);
    assert (Hzy : (f64_sign y && f64_is_zero y && (negb (f64_sign x) && f64_is_zero x))%bool = false)
      by (apply andb_false_iff in Hzero as [Hz|Hz]; rewrite Hz; now repeat rewrite andb_false_r).
  all: rewrite Hzx, Hzy, sail_fle_D_flags; rewrite ?(orb_comm (f64_is_snan y)).
  all: unfold f64_minmax_ordered_le.
  - now rewrite (sail_fle_D_ordered_bits x y Hzero).
  - assert (Hrev : (f64_is_zero y && f64_is_zero x)%bool = false)
      by now rewrite andb_comm.
    now rewrite (sail_fle_D_ordered_bits y x Hrev).
Qed.

Local Lemma sail_fp_minmax_S_nan_inputs (op : FpMinMaxOp) (x y : word32) :
  (f32_is_nan x || f32_is_nan y)%bool = true ->
  fp_sail_min_S op x y = (match op with FpMIN => eval_fmin32 x y | FpMAX => eval_fmax32 x y end).
Proof.
  intro Hnan.
  assert (Hcanon : Sail.canonical_NaN_S tt = canon_nan32) by
    (apply bv_eq; vm_compute; reflexivity).
  destruct op; unfold fp_sail_min_S, eval_fmin32, eval_fmax32.
  all: rewrite (surjective_pairing (Sail.fle_S x y true))
       || rewrite (surjective_pairing (Sail.fle_S y x true)).
  all: cbn beta iota zeta.
  all: rewrite !sail_minmax_S_nan, sail_fle_S_flags.
  all: rewrite ?(orb_comm (f32_is_snan y)).
  all: rewrite Hcanon.
  all: destruct (f32_is_nan x), (f32_is_nan y); [reflexivity|reflexivity|reflexivity|discriminate].
Qed.

Local Lemma fp_zero_parts_S (x : word32) :
  f32_is_zero x = true -> bv_extract 23 8 x = Z_to_bv 8 0 /\
    bv_extract 0 23 x = Z_to_bv 23 0.
Proof.
  unfold f32_is_zero, f32_exp, f32_frac.
  intro Hzero. apply bool_decide_eq_true in Hzero as [He Hf].
  split; apply bv_eq; assumption.
Qed.

Local Lemma sail_fp_minmax_S_zero_inputs (op : FpMinMaxOp) (x y : word32) :
  (f32_is_nan x || f32_is_nan y)%bool = false ->
  (f32_is_zero x && f32_is_zero y)%bool = true ->
  fp_sail_min_S op x y = (match op with FpMIN => eval_fmin32 x y | FpMAX => eval_fmax32 x y end).
Proof.
  intros Hnan Hzero.
  apply orb_false_iff in Hnan as [Hnx Hny].
  pose proof Hzero as Hz. apply andb_true_iff in Hz as [Hzx Hzy].
  destruct (sail_fle_S_zero_cases x) as [Hxneg Hxpos].
  destruct (sail_fle_S_zero_cases y) as [Hyneg Hypos].
  assert (Heq : f32_sign x = f32_sign y -> x = y).
  { intro Hsign. apply sail_fsplit_S_injective; [exact Hsign| |].
    - now rewrite (proj1 (fp_zero_parts_S x Hzx)), (proj1 (fp_zero_parts_S y Hzy)).
    - now rewrite (proj2 (fp_zero_parts_S x Hzx)), (proj2 (fp_zero_parts_S y Hzy)). }
  destruct op; unfold fp_sail_min_S, eval_fmin32, eval_fmax32.
  all: rewrite (surjective_pairing (Sail.fle_S x y true))
       || rewrite (surjective_pairing (Sail.fle_S y x true)).
  all: cbn beta iota zeta.
  all: rewrite !sail_minmax_S_nan, sail_fle_S_flags.
  all: rewrite ?(orb_comm (f32_is_snan y)).
  all: rewrite Hnx, Hny, Hxneg, Hxpos, Hyneg, Hypos, Hzx, Hzy.
  all: destruct (f32_sign x), (f32_sign y); try reflexivity.
  all: specialize (Heq eq_refl); subst x.
  all: destruct (fst (Sail.fle_S y y true)); reflexivity.
Qed.

Theorem sail_fp_minmax_S_selection (op : FpMinMaxOp) (x y : word32) :
  fp_sail_min_S op x y = (match op with FpMIN => eval_fmin32 x y | FpMAX => eval_fmax32 x y end).
Proof.
  destruct (f32_is_nan x || f32_is_nan y)%bool eqn:Hnan.
  - now apply sail_fp_minmax_S_nan_inputs.
  - destruct (f32_is_zero x && f32_is_zero y)%bool eqn:Hzero.
    + now apply sail_fp_minmax_S_zero_inputs.
    + now apply sail_fp_minmax_S_ordered_inputs.
Qed.

Local Lemma sail_fp_minmax_D_nan_inputs (op : FpMinMaxOp) (x y : word64) :
  (f64_is_nan x || f64_is_nan y)%bool = true ->
  fp_sail_min_D op x y = (match op with FpMIN => eval_fmin64 x y | FpMAX => eval_fmax64 x y end).
Proof.
  intro Hnan.
  assert (Hcanon : Sail.canonical_NaN_D tt = canon_nan64) by
    (apply bv_eq; vm_compute; reflexivity).
  destruct op; unfold fp_sail_min_D, eval_fmin64, eval_fmax64.
  all: rewrite (surjective_pairing (Sail.fle_D x y true))
       || rewrite (surjective_pairing (Sail.fle_D y x true)).
  all: cbn beta iota zeta.
  all: rewrite !sail_minmax_D_nan, sail_fle_D_flags.
  all: rewrite ?(orb_comm (f64_is_snan y)).
  all: rewrite Hcanon.
  all: destruct (f64_is_nan x), (f64_is_nan y); [reflexivity|reflexivity|reflexivity|discriminate].
Qed.

Local Lemma fp_zero_parts_D (x : word64) :
  f64_is_zero x = true -> bv_extract 52 11 x = Z_to_bv 11 0 /\
    bv_extract 0 52 x = Z_to_bv 52 0.
Proof.
  unfold f64_is_zero, f64_exp, f64_frac.
  intro Hzero. apply bool_decide_eq_true in Hzero as [He Hf].
  split; apply bv_eq; assumption.
Qed.

Local Lemma sail_fp_minmax_D_zero_inputs (op : FpMinMaxOp) (x y : word64) :
  (f64_is_nan x || f64_is_nan y)%bool = false ->
  (f64_is_zero x && f64_is_zero y)%bool = true ->
  fp_sail_min_D op x y = (match op with FpMIN => eval_fmin64 x y | FpMAX => eval_fmax64 x y end).
Proof.
  intros Hnan Hzero.
  apply orb_false_iff in Hnan as [Hnx Hny].
  pose proof Hzero as Hz. apply andb_true_iff in Hz as [Hzx Hzy].
  destruct (sail_fle_D_zero_cases x) as [Hxneg Hxpos].
  destruct (sail_fle_D_zero_cases y) as [Hyneg Hypos].
  assert (Heq : f64_sign x = f64_sign y -> x = y).
  { intro Hsign. apply sail_fsplit_D_injective; [exact Hsign| |].
    - now rewrite (proj1 (fp_zero_parts_D x Hzx)), (proj1 (fp_zero_parts_D y Hzy)).
    - now rewrite (proj2 (fp_zero_parts_D x Hzx)), (proj2 (fp_zero_parts_D y Hzy)). }
  destruct op; unfold fp_sail_min_D, eval_fmin64, eval_fmax64.
  all: rewrite (surjective_pairing (Sail.fle_D x y true))
       || rewrite (surjective_pairing (Sail.fle_D y x true)).
  all: cbn beta iota zeta.
  all: rewrite !sail_minmax_D_nan, sail_fle_D_flags.
  all: rewrite ?(orb_comm (f64_is_snan y)).
  all: rewrite Hnx, Hny, Hxneg, Hxpos, Hyneg, Hypos, Hzx, Hzy.
  all: destruct (f64_sign x), (f64_sign y); try reflexivity.
  all: specialize (Heq eq_refl); subst x.
  all: destruct (fst (Sail.fle_D y y true)); reflexivity.
Qed.

Theorem sail_fp_minmax_D_selection (op : FpMinMaxOp) (x y : word64) :
  fp_sail_min_D op x y = (match op with FpMIN => eval_fmin64 x y | FpMAX => eval_fmax64 x y end).
Proof.
  destruct (f64_is_nan x || f64_is_nan y)%bool eqn:Hnan.
  - now apply sail_fp_minmax_D_nan_inputs.
  - destruct (f64_is_zero x && f64_is_zero y)%bool eqn:Hzero.
    + now apply sail_fp_minmax_D_zero_inputs.
    + now apply sail_fp_minmax_D_ordered_inputs.
Qed.
