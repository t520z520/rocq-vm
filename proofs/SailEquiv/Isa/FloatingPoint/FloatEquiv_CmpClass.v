From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge HartStateEquiv
  SailPostlude Bitfield FloatEquiv_Freg FloatEquiv_Dirty FloatEquiv_Rel
  FloatEquiv_Op FloatEquiv_Sgnj.
Module ST := sail_riscv_types.
Module Sail := sail_riscv.
Open Scope Z_scope.

(** This file proves the instruction bodies of the RV64F/D comparison family
    [FEQ]/[FLT]/[FLE] and of [FCLASS] ([S] and [D]).

    The comparison instructions read two FPRs, accrue the comparison flags,
    and write a zero-extended boolean into an integer register.  The
    classification instructions read one FPR, classify it into the RISC-V
    ten-way one-hot mask, and write that value into an integer register
    without touching [fcsr].  [float_classify] is related to the handwritten
    [eval_fclass32]/[eval_fclass64] by the bit-level decomposition lemmas
    below; the remaining theorems package the Sail runs and the resulting
    integer-register, FPR, and [fcsr] relations. *)

Lemma float_decompose32 (v : mword 32) :
  Sail.float_decompose v =
  @Build_float_bits 32 (subrange_vec_dec v 31 31)
     (bv_extract 23 8 v) (bv_extract 0 23 v).
Proof.
  unfold Sail.float_decompose.
  cbn [Z.eqb Z.sub Pos.eqb].
  rewrite sail_exp_23, sail_mant_0. reflexivity.
Qed.

Lemma float_decompose64 (v : mword 64) :
  Sail.float_decompose v =
  @Build_float_bits 64 (subrange_vec_dec v 63 63)
     (bv_extract 52 11 v) (bv_extract 0 52 v).
Proof.
  unfold Sail.float_decompose.
  cbn [Z.eqb Z.sub Pos.eqb].
  rewrite sail_exp_52, sail_mant_51_0. reflexivity.
Qed.

Lemma access_extract (n : Z) (i : N) (x : mword n) :
  access_vec_dec x (Z.of_N i) = bv_extract i 1 x.
Proof.
  unfold access_vec_dec, access_mword_dec, MachineWord.slice.
  apply bv_eq. rewrite !bv_extract_unsigned.
  unfold MachineWord.Z_idx.
  rewrite Z2N.id by (pose proof (N2Z.is_nonneg i); lia).
  reflexivity.
Qed.

Lemma sail_one_test_bit (n i : N) (x : bv n) :
  @eq_vec 1 (@bv_extract n i 1 x) ('b"1") = bv_bit x i.
Proof.
  assert (Hv : bv_unsigned (@bv_extract n i 1 x) = Z.b2z (bv_bit x i)).
  { rewrite bv_extract_unsigned, Z.shiftr_div_pow2 by lia.
    unfold bv_wrap, bv_modulus, bv_bit.
    rewrite Z.testbit_spec' by lia. reflexivity. }
  destruct (bv_bit x i) eqn:E; cbn in Hv |- *.
  - apply eq_vec_true_iff, bv_eq. exact Hv.
  - apply eq_vec_false_iff. intro H. apply (f_equal bv_unsigned) in H.
    change (bv_unsigned (@bv_extract n i 1 x) = 1) in H.
    rewrite Hv in H. cbn in H. discriminate H.
Qed.

Lemma sail_zero_test_bit (n i : N) (x : bv n) :
  @eq_vec 1 (@bv_extract n i 1 x) ('b"0") = negb (bv_bit x i).
Proof.
  assert (Hv : bv_unsigned (@bv_extract n i 1 x) = Z.b2z (bv_bit x i)).
  { rewrite bv_extract_unsigned, Z.shiftr_div_pow2 by lia.
    unfold bv_wrap, bv_modulus, bv_bit.
    rewrite Z.testbit_spec' by lia. reflexivity. }
  destruct (bv_bit x i) eqn:E; cbn in Hv |- *.
  - apply eq_vec_false_iff. intro H. apply (f_equal bv_unsigned) in H.
    change (bv_unsigned (@bv_extract n i 1 x) = 0) in H.
    rewrite Hv in H. discriminate H.
  - apply eq_vec_true_iff, bv_eq. exact Hv.
Qed.

Lemma ones8_eq : Sail.ones 8 = @Z_to_bv (MachineWord.Z_idx 8) 0xFF.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma ones11_eq : Sail.ones 11 = @Z_to_bv (MachineWord.Z_idx 11) 0x7FF.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma zeros8_eq : zeros 8 = @Z_to_bv (MachineWord.Z_idx 8) 0.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma zeros23_eq : zeros 23 = @Z_to_bv (MachineWord.Z_idx 23) 0.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma zeros52_eq : zeros 52 = @Z_to_bv (MachineWord.Z_idx 52) 0.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma eq_vec_ones8 (x : mword 8) :
  @eq_vec 8 x (Sail.ones 8) = bool_decide (bv_unsigned x = 0xFF).
Proof.
  destruct (@eq_vec 8 x (Sail.ones 8)) eqn:E;
    destruct (bool_decide (bv_unsigned x = 0xFF)) eqn:B;
    try reflexivity; exfalso.
  - apply eq_vec_true_iff in E. subst x. rewrite ones8_eq, Z_to_bv_unsigned in B.
    vm_compute in B. discriminate B.
  - apply eq_vec_false_iff in E. apply E. apply bool_decide_eq_true in B.
    apply bv_eq. rewrite B, ones8_eq, Z_to_bv_unsigned. vm_compute. reflexivity.
Qed.
Lemma eq_vec_ones11 (x : mword 11) :
  @eq_vec 11 x (Sail.ones 11) = bool_decide (bv_unsigned x = 0x7FF).
Proof.
  destruct (@eq_vec 11 x (Sail.ones 11)) eqn:E;
    destruct (bool_decide (bv_unsigned x = 0x7FF)) eqn:B;
    try reflexivity; exfalso.
  - apply eq_vec_true_iff in E. subst x. rewrite ones11_eq, Z_to_bv_unsigned in B.
    vm_compute in B. discriminate B.
  - apply eq_vec_false_iff in E. apply E. apply bool_decide_eq_true in B.
    apply bv_eq. rewrite B, ones11_eq, Z_to_bv_unsigned. vm_compute. reflexivity.
Qed.
Lemma eq_vec_zeros8 (x : mword 8) :
  @eq_vec 8 x (zeros 8) = bool_decide (bv_unsigned x = 0).
Proof.
  destruct (@eq_vec 8 x (zeros 8)) eqn:E;
    destruct (bool_decide (bv_unsigned x = 0)) eqn:B;
    try reflexivity; exfalso.
  - apply eq_vec_true_iff in E. subst x. rewrite zeros8_eq, Z_to_bv_unsigned in B.
    vm_compute in B. discriminate B.
  - apply eq_vec_false_iff in E. apply E. apply bool_decide_eq_true in B.
    apply bv_eq. rewrite B, zeros8_eq, Z_to_bv_unsigned. vm_compute. reflexivity.
Qed.
Lemma eq_vec_zeros23 (x : mword 23) :
  @eq_vec 23 x (zeros 23) = bool_decide (bv_unsigned x = 0).
Proof.
  destruct (@eq_vec 23 x (zeros 23)) eqn:E;
    destruct (bool_decide (bv_unsigned x = 0)) eqn:B;
    try reflexivity; exfalso.
  - apply eq_vec_true_iff in E. subst x. rewrite zeros23_eq, Z_to_bv_unsigned in B.
    vm_compute in B. discriminate B.
  - apply eq_vec_false_iff in E. apply E. apply bool_decide_eq_true in B.
    apply bv_eq. rewrite B, zeros23_eq, Z_to_bv_unsigned. vm_compute. reflexivity.
Qed.
Lemma eq_vec_zeros52 (x : mword 52) :
  @eq_vec 52 x (zeros 52) = bool_decide (bv_unsigned x = 0).
Proof.
  destruct (@eq_vec 52 x (zeros 52)) eqn:E;
    destruct (bool_decide (bv_unsigned x = 0)) eqn:B;
    try reflexivity; exfalso.
  - apply eq_vec_true_iff in E. subst x. rewrite zeros52_eq, Z_to_bv_unsigned in B.
    vm_compute in B. discriminate B.
  - apply eq_vec_false_iff in E. apply E. apply bool_decide_eq_true in B.
    apply bv_eq. rewrite B, zeros52_eq, Z_to_bv_unsigned. vm_compute. reflexivity.
Qed.

Lemma bv_bit_extract0_23_22 (v : mword 32) :
  bv_bit (bv_extract 0 23 v) 22 = bv_bit v 22.
Proof.
  unfold bv_bit. rewrite bv_extract_unsigned, Z.shiftr_0_r.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.sub].
  rewrite Z.mod_pow2_bits_low by lia. reflexivity.
Qed.

Lemma bv_bit_extract0_52_51 (v : mword 64) :
  bv_bit (bv_extract 0 52 v) 51 = bv_bit v 51.
Proof.
  unfold bv_bit. rewrite bv_extract_unsigned, Z.shiftr_0_r.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.sub].
  rewrite Z.mod_pow2_bits_low by lia. reflexivity.
Qed.

Lemma is_all_ones8 (x : mword 8) :
  Sail.is_all_ones x = bool_decide (bv_unsigned x = 0xFF).
Proof. unfold Sail.is_all_ones. rewrite eq_vec_ones8. reflexivity. Qed.
Lemma is_all_ones11 (x : mword 11) :
  Sail.is_all_ones x = bool_decide (bv_unsigned x = 0x7FF).
Proof. unfold Sail.is_all_ones. rewrite eq_vec_ones11. reflexivity. Qed.
Lemma is_all_zeros8 (x : mword 8) :
  Sail.is_all_zeros x = bool_decide (bv_unsigned x = 0).
Proof. unfold Sail.is_all_zeros. rewrite eq_vec_zeros8. reflexivity. Qed.
Lemma is_all_zeros23 (x : mword 23) :
  Sail.is_all_zeros x = bool_decide (bv_unsigned x = 0).
Proof. unfold Sail.is_all_zeros. rewrite eq_vec_zeros23. reflexivity. Qed.
Lemma is_all_zeros52 (x : mword 52) :
  Sail.is_all_zeros x = bool_decide (bv_unsigned x = 0).
Proof. unfold Sail.is_all_zeros. rewrite eq_vec_zeros52. reflexivity. Qed.
Lemma is_highest_zero23 (x : mword 23) :
  Sail.is_highest_zero x = negb (bv_bit x 22).
Proof.
  unfold Sail.is_highest_zero.
  change (access_vec_dec x (23 - 1)) with (access_vec_dec x (Z.of_N 22)).
  rewrite access_extract. cbn [Z.of_N]. rewrite sail_zero_test_bit. reflexivity.
Qed.
Lemma is_highest_one23 (x : mword 23) :
  Sail.is_highest_one x = bv_bit x 22.
Proof.
  unfold Sail.is_highest_one.
  change (access_vec_dec x (23 - 1)) with (access_vec_dec x (Z.of_N 22)).
  rewrite access_extract. cbn [Z.of_N]. rewrite sail_one_test_bit. reflexivity.
Qed.
Lemma is_highest_zero52 (x : mword 52) :
  Sail.is_highest_zero x = negb (bv_bit x 51).
Proof.
  unfold Sail.is_highest_zero.
  change (access_vec_dec x (52 - 1)) with (access_vec_dec x (Z.of_N 51)).
  rewrite access_extract. cbn [Z.of_N]. rewrite sail_zero_test_bit. reflexivity.
Qed.
Lemma is_highest_one52 (x : mword 52) :
  Sail.is_highest_one x = bv_bit x 51.
Proof.
  unfold Sail.is_highest_one.
  change (access_vec_dec x (52 - 1)) with (access_vec_dec x (Z.of_N 51)).
  rewrite access_extract. cbn [Z.of_N]. rewrite sail_one_test_bit. reflexivity.
Qed.


Lemma zeros11_eq : zeros 11 = @Z_to_bv (MachineWord.Z_idx 11) 0.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma eq_vec_zeros11 (x : mword 11) :
  @eq_vec 11 x (zeros 11) = bool_decide (bv_unsigned x = 0).
Proof.
  destruct (@eq_vec 11 x (zeros 11)) eqn:E;
    destruct (bool_decide (bv_unsigned x = 0)) eqn:B;
    try reflexivity; exfalso.
  - apply eq_vec_true_iff in E. subst x. rewrite zeros11_eq, Z_to_bv_unsigned in B.
    vm_compute in B. discriminate B.
  - apply eq_vec_false_iff in E. apply E. apply bool_decide_eq_true in B.
    apply bv_eq. rewrite B, zeros11_eq, Z_to_bv_unsigned. vm_compute. reflexivity.
Qed.
Lemma is_all_zeros11 (x : mword 11) :
  Sail.is_all_zeros x = bool_decide (bv_unsigned x = 0).
Proof. unfold Sail.is_all_zeros. rewrite eq_vec_zeros11. reflexivity. Qed.

Lemma sail_f32_is_nan (v : mword 32) :
  Sail.float_is_nan v = f32_is_nan v.
Proof.
  unfold Sail.float_is_nan, f32_is_nan.
  rewrite float_decompose32.
  cbn [float_bits_exp float_bits_mantissa].
  rewrite is_all_ones8, is_all_zeros23.
  rewrite bool_decide_and, bool_decide_not.
  unfold f32_exp, f32_frac. reflexivity.
Qed.

Lemma sail_f32_is_snan (v : mword 32) :
  Sail.float_is_snan v = f32_is_snan v.
Proof.
  unfold Sail.float_is_snan, f32_is_snan.
  rewrite float_decompose32.
  cbn [float_bits_mantissa].
  rewrite sail_f32_is_nan, is_highest_zero23, bv_bit_extract0_23_22.
  reflexivity.
Qed.

Lemma sail_f32_is_qnan (v : mword 32) :
  Sail.float_is_qnan v = f32_is_qnan v.
Proof.
  unfold Sail.float_is_qnan, f32_is_qnan.
  rewrite float_decompose32.
  cbn [float_bits_mantissa].
  rewrite sail_f32_is_nan, is_highest_one23, bv_bit_extract0_23_22.
  reflexivity.
Qed.

Lemma sail_f32_is_inf (v : mword 32) :
  Sail.float_is_inf v = f32_is_inf v.
Proof.
  unfold Sail.float_is_inf, f32_is_inf.
  rewrite float_decompose32.
  cbn [float_bits_exp float_bits_mantissa].
  rewrite is_all_ones8, is_all_zeros23.
  rewrite bool_decide_and.
  unfold f32_exp, f32_frac. reflexivity.
Qed.

Lemma sail_f32_is_zero (v : mword 32) :
  Sail.float_is_zero v = f32_is_zero v.
Proof.
  unfold Sail.float_is_zero, f32_is_zero.
  rewrite float_decompose32.
  cbn [float_bits_exp float_bits_mantissa].
  rewrite is_all_zeros8, is_all_zeros23.
  rewrite bool_decide_and.
  unfold f32_exp, f32_frac. reflexivity.
Qed.

Lemma sail_f32_is_subnormal (v : mword 32) :
  Sail.float_is_subnormal v = f32_is_subnormal v.
Proof.
  unfold Sail.float_is_subnormal, f32_is_subnormal.
  rewrite float_decompose32.
  cbn [float_bits_exp float_bits_mantissa].
  rewrite is_all_zeros8, is_all_zeros23.
  rewrite bool_decide_and, bool_decide_not.
  unfold f32_exp, f32_frac. reflexivity.
Qed.

Lemma sail_f32_is_normal (v : mword 32) :
  Sail.float_is_normal v =
    bool_decide (f32_exp v <> 0xFF /\ f32_exp v <> 0).
Proof.
  unfold Sail.float_is_normal.
  rewrite float_decompose32.
  cbn [float_bits_exp].
  rewrite is_all_ones8, is_all_zeros8.
  rewrite <- bool_decide_not, <- bool_decide_not, <- bool_decide_and.
  unfold f32_exp. reflexivity.
Qed.

Lemma sail_f32_is_positive (v : mword 32) :
  Sail.float_is_positive v = negb (f32_sign v).
Proof.
  unfold Sail.float_is_positive, Sail.is_highest_zero, f32_sign.
  change (access_vec_dec v (32 - 1)) with (access_vec_dec v (Z.of_N 31)).
  rewrite access_extract. cbn [Z.of_N]. rewrite sail_zero_test_bit. reflexivity.
Qed.

Lemma sail_f64_is_nan (v : mword 64) :
  Sail.float_is_nan v = f64_is_nan v.
Proof.
  unfold Sail.float_is_nan, f64_is_nan.
  rewrite float_decompose64.
  cbn [float_bits_exp float_bits_mantissa].
  rewrite is_all_ones11, is_all_zeros52.
  rewrite bool_decide_and, bool_decide_not.
  unfold f64_exp, f64_frac. reflexivity.
Qed.

Lemma sail_f64_is_snan (v : mword 64) :
  Sail.float_is_snan v = f64_is_snan v.
Proof.
  unfold Sail.float_is_snan, f64_is_snan.
  rewrite float_decompose64.
  cbn [float_bits_mantissa].
  rewrite sail_f64_is_nan, is_highest_zero52, bv_bit_extract0_52_51.
  reflexivity.
Qed.

Lemma sail_f64_is_qnan (v : mword 64) :
  Sail.float_is_qnan v = f64_is_qnan v.
Proof.
  unfold Sail.float_is_qnan, f64_is_qnan.
  rewrite float_decompose64.
  cbn [float_bits_mantissa].
  rewrite sail_f64_is_nan, is_highest_one52, bv_bit_extract0_52_51.
  reflexivity.
Qed.

Lemma sail_f64_is_inf (v : mword 64) :
  Sail.float_is_inf v = f64_is_inf v.
Proof.
  unfold Sail.float_is_inf, f64_is_inf.
  rewrite float_decompose64.
  cbn [float_bits_exp float_bits_mantissa].
  rewrite is_all_ones11, is_all_zeros52.
  rewrite bool_decide_and.
  unfold f64_exp, f64_frac. reflexivity.
Qed.

Lemma sail_f64_is_zero (v : mword 64) :
  Sail.float_is_zero v = f64_is_zero v.
Proof.
  unfold Sail.float_is_zero, f64_is_zero.
  rewrite float_decompose64.
  cbn [float_bits_exp float_bits_mantissa].
  rewrite is_all_zeros11, is_all_zeros52.
  rewrite bool_decide_and.
  unfold f64_exp, f64_frac. reflexivity.
Qed.

Lemma sail_f64_is_subnormal (v : mword 64) :
  Sail.float_is_subnormal v = f64_is_subnormal v.
Proof.
  unfold Sail.float_is_subnormal, f64_is_subnormal.
  rewrite float_decompose64.
  cbn [float_bits_exp float_bits_mantissa].
  rewrite is_all_zeros11, is_all_zeros52.
  rewrite bool_decide_and, bool_decide_not.
  unfold f64_exp, f64_frac. reflexivity.
Qed.

Lemma sail_f64_is_normal (v : mword 64) :
  Sail.float_is_normal v =
    bool_decide (f64_exp v <> 0x7FF /\ f64_exp v <> 0).
Proof.
  unfold Sail.float_is_normal.
  rewrite float_decompose64.
  cbn [float_bits_exp].
  rewrite is_all_ones11, is_all_zeros11.
  rewrite <- bool_decide_not, <- bool_decide_not, <- bool_decide_and.
  unfold f64_exp. reflexivity.
Qed.

Lemma sail_f64_is_positive (v : mword 64) :
  Sail.float_is_positive v = negb (f64_sign v).
Proof.
  unfold Sail.float_is_positive, Sail.is_highest_zero, f64_sign.
  change (access_vec_dec v (64 - 1)) with (access_vec_dec v (Z.of_N 63)).
  rewrite access_extract. cbn [Z.of_N]. rewrite sail_zero_test_bit. reflexivity.
Qed.

Definition fp_class_bit (c : float_class) : Z :=
  match c with
  | float_class_negative_inf => 0
  | float_class_negative_normal => 1
  | float_class_negative_subnormal => 2
  | float_class_negative_zero => 3
  | float_class_positive_zero => 4
  | float_class_positive_subnormal => 5
  | float_class_positive_normal => 6
  | float_class_positive_inf => 7
  | float_class_snan => 8
  | float_class_qnan => 9
  end.

Lemma onehot_class (c : float_class) :
  Sail.zero_extend' 64 (Sail.float_class_onehot_bits_forwards c) =
  Z_to_bv 64 (Z.shiftl 1 (fp_class_bit c)).
Proof. destruct c; apply bv_eq; vm_compute; reflexivity. Qed.

Lemma f32_nan_snan_or_qnan (v : mword 32)
    (Hnan : f32_is_nan v = true) :
  f32_is_snan v = true \/ f32_is_qnan v = true.
Proof.
  destruct (f32_is_snan v) eqn:Hs; [left; reflexivity|].
  destruct (f32_is_qnan v) eqn:Hq; [right; reflexivity|].
  exfalso.
  unfold f32_is_snan in Hs.
  unfold f32_is_qnan in Hq.
  rewrite Hnan in Hs, Hq.
  cbn [andb] in Hs, Hq.
  apply negb_false_iff in Hs.
  congruence.
Qed.

Local Ltac solve_class_bool :=
  repeat match goal with
  | |- context [bool_decide ?P] =>
      first [ rewrite (bool_decide_true P) by (cbn; auto; lia)
            | rewrite (bool_decide_false P) by (cbn; auto; lia) ]
  end.

Local Ltac class_simp :=
  unfold eval_fclass32, eval_fclass64,
    f32_is_snan, f32_is_qnan, f32_is_nan, f32_is_zero,
    f32_is_subnormal, f32_is_inf,
    f64_is_snan, f64_is_qnan, f64_is_nan, f64_is_zero,
    f64_is_subnormal, f64_is_inf in *;
  solve_class_bool.

Lemma f32_classify_eval (v : mword 32) :
  exists cls,
    Sail.float_classify v = ST.returnM cls /\
    Sail.zero_extend' 64 (Sail.float_class_onehot_bits_forwards cls) = eval_fclass32 v.
Proof.
  unfold Sail.float_classify.
  rewrite sail_f32_is_snan, sail_f32_is_qnan, sail_f32_is_zero,
    sail_f32_is_subnormal, sail_f32_is_normal, sail_f32_is_inf,
    sail_f32_is_positive.
  destruct (Z.eq_dec (f32_exp v) 0xFF) as [HFF|HFF].
  - destruct (Z.eq_dec (f32_frac v) 0) as [HF0|HF0].
    + destruct (f32_sign v) eqn:S.
      * exists float_class_negative_inf. split.
        -- class_simp. cbn. reflexivity.
        -- rewrite onehot_class. class_simp. rewrite S. cbn. reflexivity.
      * exists float_class_positive_inf. split.
        -- class_simp. cbn. reflexivity.
        -- rewrite onehot_class. class_simp. rewrite S. cbn. reflexivity.
    + assert (Hnan : f32_is_nan v = true).
      { unfold f32_is_nan. apply bool_decide_true. split; assumption. }
      destruct (f32_is_snan v) eqn:Hs.
      * exists float_class_snan. split.
        -- cbn. reflexivity.
        -- rewrite onehot_class. unfold eval_fclass32, f32_is_snan in *.
           rewrite Hs. cbn. reflexivity.
      * destruct (f32_nan_snan_or_qnan v Hnan) as [Hsn|Hqn].
        { rewrite Hsn in Hs. discriminate Hs. }
        exists float_class_qnan. split.
        -- rewrite Hqn. cbn. reflexivity.
        -- rewrite onehot_class. unfold eval_fclass32, f32_is_snan, f32_is_qnan in *.
           rewrite Hs, Hqn. cbn. reflexivity.
  - destruct (Z.eq_dec (f32_exp v) 0) as [HE0|HE0].
    + destruct (Z.eq_dec (f32_frac v) 0) as [HF0|HF0].
      * destruct (f32_sign v) eqn:S.
        -- exists float_class_negative_zero. split.
           ++ class_simp. cbn. reflexivity.
           ++ rewrite onehot_class. class_simp. rewrite S. cbn. reflexivity.
        -- exists float_class_positive_zero. split.
           ++ class_simp. cbn. reflexivity.
           ++ rewrite onehot_class. class_simp. rewrite S. cbn. reflexivity.
      * destruct (f32_sign v) eqn:S.
        -- exists float_class_negative_subnormal. split.
           ++ class_simp. cbn. reflexivity.
           ++ rewrite onehot_class. class_simp. rewrite S. cbn. reflexivity.
        -- exists float_class_positive_subnormal. split.
           ++ class_simp. cbn. reflexivity.
           ++ rewrite onehot_class. class_simp. rewrite S. cbn. reflexivity.
    + destruct (f32_sign v) eqn:S.
      * exists float_class_negative_normal. split.
        -- class_simp. cbn. reflexivity.
        -- rewrite onehot_class. class_simp. rewrite S. cbn. reflexivity.
      * exists float_class_positive_normal. split.
        -- class_simp. cbn. reflexivity.
        -- rewrite onehot_class. class_simp. rewrite S. cbn. reflexivity.
Qed.

Lemma f64_nan_snan_or_qnan (v : mword 64)
    (Hnan : f64_is_nan v = true) :
  f64_is_snan v = true \/ f64_is_qnan v = true.
Proof.
  destruct (f64_is_snan v) eqn:Hs; [left; reflexivity|].
  destruct (f64_is_qnan v) eqn:Hq; [right; reflexivity|].
  exfalso.
  unfold f64_is_snan in Hs.
  unfold f64_is_qnan in Hq.
  rewrite Hnan in Hs, Hq.
  cbn [andb] in Hs, Hq.
  apply negb_false_iff in Hs.
  congruence.
Qed.

Lemma f64_classify_eval (v : mword 64) :
  exists cls,
    Sail.float_classify v = ST.returnM cls /\
    Sail.zero_extend' 64 (Sail.float_class_onehot_bits_forwards cls) = eval_fclass64 v.
Proof.
  unfold Sail.float_classify.
  rewrite sail_f64_is_snan, sail_f64_is_qnan, sail_f64_is_zero,
    sail_f64_is_subnormal, sail_f64_is_normal, sail_f64_is_inf,
    sail_f64_is_positive.
  destruct (Z.eq_dec (f64_exp v) 0x7FF) as [HFF|HFF].
  - destruct (Z.eq_dec (f64_frac v) 0) as [HF0|HF0].
    + destruct (f64_sign v) eqn:S.
      * exists float_class_negative_inf. split.
        -- class_simp. cbn. reflexivity.
        -- rewrite onehot_class. class_simp. rewrite S. cbn. reflexivity.
      * exists float_class_positive_inf. split.
        -- class_simp. cbn. reflexivity.
        -- rewrite onehot_class. class_simp. rewrite S. cbn. reflexivity.
    + assert (Hnan : f64_is_nan v = true).
      { unfold f64_is_nan. apply bool_decide_true. split; assumption. }
      destruct (f64_is_snan v) eqn:Hs.
      * exists float_class_snan. split.
        -- cbn. reflexivity.
        -- rewrite onehot_class. unfold eval_fclass64, f64_is_snan in *.
           rewrite Hs. cbn. reflexivity.
      * destruct (f64_nan_snan_or_qnan v Hnan) as [Hsn|Hqn].
        { rewrite Hsn in Hs. discriminate Hs. }
        exists float_class_qnan. split.
        -- rewrite Hqn. cbn. reflexivity.
        -- rewrite onehot_class. unfold eval_fclass64, f64_is_snan, f64_is_qnan in *.
           rewrite Hs, Hqn. cbn. reflexivity.
  - destruct (Z.eq_dec (f64_exp v) 0) as [HE0|HE0].
    + destruct (Z.eq_dec (f64_frac v) 0) as [HF0|HF0].
      * destruct (f64_sign v) eqn:S.
        -- exists float_class_negative_zero. split.
           ++ class_simp. cbn. reflexivity.
           ++ rewrite onehot_class. class_simp. rewrite S. cbn. reflexivity.
        -- exists float_class_positive_zero. split.
           ++ class_simp. cbn. reflexivity.
           ++ rewrite onehot_class. class_simp. rewrite S. cbn. reflexivity.
      * destruct (f64_sign v) eqn:S.
        -- exists float_class_negative_subnormal. split.
           ++ class_simp. cbn. reflexivity.
           ++ rewrite onehot_class. class_simp. rewrite S. cbn. reflexivity.
        -- exists float_class_positive_subnormal. split.
           ++ class_simp. cbn. reflexivity.
           ++ rewrite onehot_class. class_simp. rewrite S. cbn. reflexivity.
    + destruct (f64_sign v) eqn:S.
      * exists float_class_negative_normal. split.
        -- class_simp. cbn. reflexivity.
        -- rewrite onehot_class. class_simp. rewrite S. cbn. reflexivity.
      * exists float_class_positive_normal. split.
        -- class_simp. cbn. reflexivity.
        -- rewrite onehot_class. class_simp. rewrite S. cbn. reflexivity.
Qed.

Lemma sail_bool_extend64 (b : bool) :
  @Sail.zero_extend' 1 64 (Sail.bool_to_bit b) = bool_to_bv 64 b.
Proof. destruct b; apply bv_eq; reflexivity. Qed.

Lemma sail_xwrite_fcsr s r v :
  ST.register_lookup fp_fcsr_reg (sail_xwrite s r v) =
  ST.register_lookup fp_fcsr_reg s.
Proof.
  unfold sail_xwrite. destruct (sail_xreg r); [|reflexivity].
  apply register_lookup_set_other. reflexivity.
Qed.

Lemma sail_xreg_beq_mstatus r x (Hx : sail_xreg r = Some x) :
  ST.register_beq (ST.R_bitvector_64 x) fp_mstatus_reg = false.
Proof.
  cbn [ST.register_beq ST.register_bitvector_64_beq].
  apply Z.eqb_neq. intro H.
  pose proof (sail_xreg_ordinal_range r x Hx) as Hr.
  pose proof fp_num_mstatus as Hm.
  change (ST.num_of_register_bitvector_64 x =
          ST.num_of_register_bitvector_64 ST.mstatus) in H.
  rewrite Hm in H. lia.
Qed.

Lemma sail_xread_accrue s fl :
  forall r, sail_xread (fp_accrue_fflags s fl) r = sail_xread s r.
Proof.
  intro r. unfold sail_xread.
  destruct (sail_xreg r) as [x|] eqn:Hx; [|reflexivity].
  unfold fp_accrue_fflags.
  destruct (@neq_vec 5 (fp_get_fflags (ST.register_lookup fp_fcsr_reg s))
    (@or_vec 5 (fp_get_fflags (ST.register_lookup fp_fcsr_reg s)) fl)).
  - unfold fp_dirty_fd.
    rewrite !(register_lookup_set_other fp_mstatus_reg (ST.R_bitvector_64 x))
      by (exact (sail_xreg_beq_mstatus r x Hx)).
    unfold fp_get_fflags, fp_set_fflags, fp_write_freg.
    rewrite (register_lookup_set_other fp_fcsr_reg (ST.R_bitvector_64 x))
      by reflexivity.
    reflexivity.
  - unfold fp_get_fflags, fp_set_fflags, fp_write_freg.
    rewrite (register_lookup_set_other fp_fcsr_reg (ST.R_bitvector_64 x))
      by reflexivity.
    reflexivity.
Qed.

Lemma R_xregs_accrue h s fl :
  R_xregs h s -> R_xregs h (fp_accrue_fflags s fl).
Proof.
  intros H r. rewrite sail_xread_accrue. apply H.
Qed.

Lemma sail_freg_beq_xreg r q x
    (Hx : sail_xreg r = Some x) :
  ST.register_beq (ST.R_bitvector_64 (sail_freg q)) (ST.R_bitvector_64 x) = false.
Proof.
  cbn [ST.register_beq ST.register_bitvector_64_beq].
  apply Z.eqb_neq. intro H.
  pose proof (sail_freg_ordinal q) as Hf.
  pose proof (sail_xreg_ordinal_range r x Hx) as Hr.
  pose proof (bv_unsigned_in_range 5 q) as Hq.
  change (0 <= bv_unsigned q < 32) in Hq.
  change (ST.num_of_register_bitvector_64 (sail_freg q) =
          ST.num_of_register_bitvector_64 x) in H.
  lia.
Qed.

Lemma sail_fread_xwrite s r v q :
  sail_fread (sail_xwrite s r v) q = sail_fread s q.
Proof.
  unfold sail_fread, sail_xwrite.
  destruct (sail_xreg r) as [x|] eqn:Hx; [|reflexivity].
  apply (register_lookup_set_other (SailBridge.ST.R_bitvector_64 x)
    (SailBridge.ST.R_bitvector_64 (sail_freg q)) v s).
  apply sail_freg_beq_xreg with (r := r). exact Hx.
Qed.

Lemma R_fregs_xwrite_accrue h s fl r v :
  R_fregs h s ->
  R_fregs (write_xreg h r v)
    (sail_xwrite (fp_accrue_fflags s fl) r v).
Proof.
  intros H q. rewrite sail_fread_xwrite.
  unfold write_xreg.
  destruct (bool_decide (bv_unsigned r = 0));
    exact (R_fregs_accrue h s fl H q).
Qed.

Lemma R_fcsr_xwrite_accrue h s fl r v :
  R_fcsr (hart_csr h) s ->
  R_fcsr (hart_csr (set_csr (write_xreg h r v) (accrue_fflags (hart_csr h) fl)))
    (sail_xwrite (fp_accrue_fflags s fl) r v).
Proof.
  intro H. unfold R_fcsr. rewrite sail_xwrite_fcsr.
  change (R_fcsr (accrue_fflags (hart_csr h) fl) (fp_accrue_fflags s fl)).
  apply (R_fcsr_accrue_bridge_holds (hart_csr h) s fl H).
Qed.

Definition fp_cmp_op_S (op : FpCmpOp) : ST.f_bin_op_x_S :=
  match op with FpEQ => ST.FEQ_S | FpLT => ST.FLT_S | FpLE => ST.FLE_S end.

Definition fp_cmp_op_D (op : FpCmpOp) : ST.f_bin_x_op_D :=
  match op with FpEQ => ST.FEQ_D | FpLT => ST.FLT_D | FpLE => ST.FLE_D end.

Definition fp_sail_cmp_S (op : FpCmpOp) (x y : mword 32) : fp_flags * bool :=
  match op with
  | FpEQ => Sail.riscv_f32Eq x y
  | FpLT => Sail.riscv_f32Lt x y
  | FpLE => Sail.riscv_f32Le x y
  end.

Definition fp_sail_cmp_D (op : FpCmpOp) (x y : mword 64) : fp_flags * bool :=
  match op with
  | FpEQ => Sail.riscv_f64Eq x y
  | FpLT => Sail.riscv_f64Lt x y
  | FpLE => Sail.riscv_f64Le x y
  end.

Lemma fp_eval_cmp_S_pair h s rd rs1 rs2 op fl0 b0
    (Hrf : R_fregs h s)
    (Eb : fp_sail_cmp_S op
      (unbox_f32 (sail_fread s rs1)) (unbox_f32 (sail_fread s rs2)) = (fl0, b0)) :
  @eval_fp_to_int_instr SailFloatOps h (I_FCmp Fp32 op rd rs1 rs2) =
  Some (fl0, bool_to_bv 64 b0).
Proof.
  destruct op; cbn [fp_sail_cmp_S] in Eb;
    cbn [eval_fp_to_int_instr]; unfold read_freg; rewrite !Hrf;
    unfold SailFloatOps; cbn [fp_f32_eq fp_f32_lt fp_f32_le];
    rewrite Eb; reflexivity.
Qed.

Lemma fp_eval_cmp_D_pair h s rd rs1 rs2 op fl0 b0
    (Hrf : R_fregs h s)
    (Eb : fp_sail_cmp_D op
      (sail_fread s rs1) (sail_fread s rs2) = (fl0, b0)) :
  @eval_fp_to_int_instr SailFloatOps h (I_FCmp Fp64 op rd rs1 rs2) =
  Some (fl0, bool_to_bv 64 b0).
Proof.
  destruct op; cbn [fp_sail_cmp_D] in Eb;
    cbn [eval_fp_to_int_instr]; unfold read_freg; rewrite !Hrf;
    unfold SailFloatOps; cbn [fp_f64_eq fp_f64_lt fp_f64_le];
    rewrite Eb; reflexivity.
Qed.

Lemma execute_cmp_S_shape (rs1 rs2 rd : freg_id) (op : FpCmpOp) :
  Sail.execute (ST.F_BIN_TYPE_X_S (ST.Fregidx rs2, ST.Fregidx rs1,
    ST.Regidx rd, fp_cmp_op_S op)) =
  ST.Defs.bind (Sail.rF_or_X_S (ST.Fregidx rs1)) (fun x =>
  ST.Defs.bind (Sail.rF_or_X_S (ST.Fregidx rs2)) (fun y =>
    let '(fl, b) := fp_sail_cmp_S op x y in
    ST.Defs.bind0 (ST.Defs.bind0 (Sail.accrue_fflags fl)
      (Sail.wX_bits (ST.Regidx rd)
        (Sail.zero_extend' 64 (Sail.bool_to_bit b))))
      (ST.returnM Sail.RETIRE_SUCCESS))).
Proof.
  unfold Sail.execute. destruct op; reflexivity.
Qed.

Lemma execute_cmp_D_shape (rs1 rs2 rd : freg_id) (op : FpCmpOp) :
  Sail.execute (ST.F_BIN_X_TYPE_D (ST.Fregidx rs2, ST.Fregidx rs1,
    ST.Regidx rd, fp_cmp_op_D op)) =
  ST.Defs.bind (Sail.rF_or_X_D (ST.Fregidx rs1)) (fun x =>
  ST.Defs.bind (Sail.rF_or_X_D (ST.Fregidx rs2)) (fun y =>
    let '(fl, b) := fp_sail_cmp_D op x y in
    ST.Defs.bind0 (ST.Defs.bind0 (Sail.accrue_fflags fl)
      (Sail.wX_bits (ST.Regidx rd)
        (Sail.zero_extend' 64 (Sail.bool_to_bit b))))
      (ST.returnM Sail.RETIRE_SUCCESS))).
Proof.
  unfold Sail.execute. destruct op; reflexivity.
Qed.

Theorem execute_FCmp_S_agrees
  fallback h s rd rs1 rs2 op fl0 b0
  (Hx : R_xregs h s)
  (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : fp_sail_cmp_S op
    (unbox_f32 (sail_fread s rs1)) (unbox_f32 (sail_fread s rs2)) = (fl0, b0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_BIN_TYPE_X_S (ST.Fregidx rs2, ST.Fregidx rs1,
        ST.Regidx rd, fp_cmp_op_S op)))
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)) tr /\
    @eval_fp_to_int_instr SailFloatOps h (I_FCmp Fp32 op rd rs1 rs2) =
      Some (fl0, bool_to_bv 64 b0) /\
    R_xregs (write_xreg h rd (bool_to_bv 64 b0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)) /\
    R_fregs (set_csr (write_xreg h rd (bool_to_bv 64 b0))
      (accrue_fflags (hart_csr h) fl0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)) /\
    R_fcsr (hart_csr (set_csr (write_xreg h rd (bool_to_bv 64 b0))
      (accrue_fflags (hart_csr h) fl0)))
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)).
Proof.
  destruct (fp_rF_S_runs fallback s rs1) as [t1 H1].
  destruct (fp_rF_S_runs fallback s rs2) as [t2 H2].
  destruct (fp_accrue_fflags_runs fallback s fl0 Hvirt) as [ta Ha].
  destruct (sail_wX_bits_runs fallback (fp_accrue_fflags s fl0) rd
    (bool_to_bv 64 b0)) as [tw Hw].
  eexists.
  split.
  - rewrite execute_cmp_S_shape.
    repeat rewrite rF_or_X_S_shape.
    eapply sail_run_bind with (m := Sail.rF_S (ST.Fregidx rs1)); [exact H1 |].
    cbn beta.
    eapply sail_run_bind with (m := Sail.rF_S (ST.Fregidx rs2)); [exact H2 |].
    cbn beta.
    rewrite Eb.
    cbn beta iota.
    eapply fp_sail_run_bind0.
    + eapply fp_sail_run_bind0.
      * exact Ha.
      * rewrite sail_bool_extend64. exact Hw.
    + cbn. constructor.
  - split.
    + apply (fp_eval_cmp_S_pair h s rd rs1 rs2 op fl0 b0 Hrf Eb).
    + split.
      * apply R_xregs_write. apply R_xregs_accrue. exact Hx.
      * split.
        -- apply R_fregs_xwrite_accrue. exact Hrf.
        -- apply R_fcsr_xwrite_accrue. exact Hfcsr.
Qed.

Theorem execute_FCmp_D_agrees
  fallback h s rd rs1 rs2 op fl0 b0
  (Hx : R_xregs h s)
  (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : fp_sail_cmp_D op (sail_fread s rs1) (sail_fread s rs2) = (fl0, b0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_BIN_X_TYPE_D (ST.Fregidx rs2, ST.Fregidx rs1,
        ST.Regidx rd, fp_cmp_op_D op)))
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)) tr /\
    @eval_fp_to_int_instr SailFloatOps h (I_FCmp Fp64 op rd rs1 rs2) =
      Some (fl0, bool_to_bv 64 b0) /\
    R_xregs (write_xreg h rd (bool_to_bv 64 b0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)) /\
    R_fregs (set_csr (write_xreg h rd (bool_to_bv 64 b0))
      (accrue_fflags (hart_csr h) fl0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)) /\
    R_fcsr (hart_csr (set_csr (write_xreg h rd (bool_to_bv 64 b0))
      (accrue_fflags (hart_csr h) fl0)))
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)).
Proof.
  destruct (fp_rF_D_runs fallback s rs1) as [t1 H1].
  destruct (fp_rF_D_runs fallback s rs2) as [t2 H2].
  destruct (fp_accrue_fflags_runs fallback s fl0 Hvirt) as [ta Ha].
  destruct (sail_wX_bits_runs fallback (fp_accrue_fflags s fl0) rd
    (bool_to_bv 64 b0)) as [tw Hw].
  eexists.
  split.
  - rewrite execute_cmp_D_shape.
    repeat rewrite rF_or_X_D_shape.
    eapply sail_run_bind with (m := Sail.rF_D (ST.Fregidx rs1)); [exact H1 |].
    cbn beta.
    eapply sail_run_bind with (m := Sail.rF_D (ST.Fregidx rs2)); [exact H2 |].
    cbn beta.
    rewrite Eb.
    cbn beta iota.
    eapply fp_sail_run_bind0.
    + eapply fp_sail_run_bind0.
      * exact Ha.
      * rewrite sail_bool_extend64. exact Hw.
    + cbn. constructor.
  - split.
    + apply (fp_eval_cmp_D_pair h s rd rs1 rs2 op fl0 b0 Hrf Eb).
    + split.
      * apply R_xregs_write. apply R_xregs_accrue. exact Hx.
      * split.
        -- apply R_fregs_xwrite_accrue. exact Hrf.
        -- apply R_fcsr_xwrite_accrue. exact Hfcsr.
Qed.

Lemma bv_set_field_zero_extract32 (x : bv 32) :
  bv_set_field x 0 (bv_extract 0 5 x) = x.
Proof.
  apply bv_eq.
  unfold bv_set_field.
  rewrite Z_to_bv_unsigned.
  rewrite bv_extract_unsigned.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.sub Z.add].
  rewrite Z.shiftr_0_r.
  change (Z.shiftl (Z.ones 5) 0) with (Z.ones 5).
  rewrite Z.shiftl_0_r.
  assert (H : Z.lor (Z.land (bv_unsigned x) (Z.lnot (Z.ones 5)))
      (bv_unsigned x mod 2 ^ 5) = bv_unsigned x).
  { apply Z.bits_inj_iff'; intros k Hk.
    rewrite Z.lor_spec, Z.land_spec, Z.lnot_spec by lia.
    destruct (Z_lt_ge_dec k 5) as [Hk5|Hk5].
    - rewrite Z.mod_pow2_bits_low by lia.
      assert (Ht : Z.testbit (Z.ones 5) k = true).
      { rewrite Z.testbit_ones by lia. destruct (Z.ltb_spec k 5) as [Hlt|Hge].
        - destruct (Z.leb_spec 0 k) as [Hle|Hlt0]; [reflexivity|lia].
        - lia. }
      rewrite Ht.
      repeat rewrite Bool.andb_false_r.
      repeat rewrite Bool.andb_true_r.
      repeat rewrite Bool.orb_false_l.
      repeat rewrite Bool.orb_false_r.
      reflexivity.
    - rewrite Z.mod_pow2_bits_high by lia.
      assert (Ht : Z.testbit (Z.ones 5) k = false).
      { rewrite Z.testbit_ones by lia. destruct (Z.ltb_spec k 5) as [Hlt|Hge].
        - lia.
        - destruct (Z.leb_spec 0 k) as [Hle|Hlt0]; [reflexivity|lia]. }
      rewrite Ht.
      repeat rewrite Bool.andb_false_r.
      repeat rewrite Bool.andb_true_r.
      repeat rewrite Bool.orb_false_l.
      repeat rewrite Bool.orb_false_r.
      reflexivity. }
  rewrite H.
  apply Z.mod_small. pose proof (bv_unsigned_in_range 32 x) as Hx.
  change (bv_modulus 32) with (2 ^ 32) in Hx. lia.
Qed.

Lemma csr_fcsr_accrue_none cs :
  csr_fcsr (accrue_fflags cs fflag_NONE) = csr_fcsr cs.
Proof.
  unfold accrue_fflags, fflag_NONE.
  set (old := bv_extract 0 5 (csr_fcsr cs)).
  assert (Hnew : bv_or old (Z_to_bv 5 0) = old).
  { apply bv_eq. rewrite bv_or_unsigned.
    rewrite Z_to_bv_unsigned.
    unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.sub].
    rewrite Z.mod_small by lia. rewrite Z.lor_0_r.
    reflexivity. }
  rewrite Hnew.
  assert (Hset : bv_set_field (csr_fcsr cs) 0 old = csr_fcsr cs).
  { unfold old. apply bv_set_field_zero_extract32. }
  rewrite Hset.
  destruct (bool_decide (old <> old)); reflexivity.
Qed.

Lemma R_fregs_xwrite h s r v :
  R_fregs h s -> R_fregs (write_xreg h r v) (sail_xwrite s r v).
Proof.
  intros H q. rewrite sail_fread_xwrite.
  unfold write_xreg.
  destruct (bool_decide (bv_unsigned r = 0)); exact (H q).
Qed.

Lemma R_fcsr_xwrite_none h s r v :
  R_fcsr (hart_csr h) s ->
  R_fcsr (hart_csr (set_csr (write_xreg h r v)
    (accrue_fflags (hart_csr h) fflag_NONE))) (sail_xwrite s r v).
Proof.
  intro H. unfold R_fcsr. rewrite sail_xwrite_fcsr.
  change (R_fcsr (accrue_fflags (hart_csr h) fflag_NONE) s).
  unfold R_fcsr. rewrite csr_fcsr_accrue_none. exact H.
Qed.

Lemma fp_eval_class_S_pair h s rd rs1
    (Hrf : R_fregs h s) :
  @eval_fp_to_int_instr SailFloatOps h (I_FClass Fp32 rd rs1) =
  Some (fflag_NONE, eval_fclass32 (unbox_f32 (sail_fread s rs1))).
Proof.
  cbn [eval_fp_to_int_instr]. unfold read_freg. rewrite Hrf. reflexivity.
Qed.

Lemma fp_eval_class_D_pair h s rd rs1
    (Hrf : R_fregs h s) :
  @eval_fp_to_int_instr SailFloatOps h (I_FClass Fp64 rd rs1) =
  Some (fflag_NONE, eval_fclass64 (sail_fread s rs1)).
Proof.
  cbn [eval_fp_to_int_instr]. unfold read_freg. rewrite Hrf. reflexivity.
Qed.

Lemma execute_class_S_shape (rs1 : freg_id) (rd : reg_id) :
  Sail.execute (ST.F_UN_TYPE_X_S (ST.Fregidx rs1, ST.Regidx rd, ST.FCLASS_S)) =
  ST.Defs.bind (Sail.rF_or_X_S (ST.Fregidx rs1)) (fun x =>
  ST.Defs.bind (Sail.float_classify x) (fun cls =>
  ST.Defs.bind0 (Sail.wX_bits (ST.Regidx rd)
    (Sail.zero_extend' 64 (Sail.float_class_onehot_bits_forwards cls)))
    (ST.returnM Sail.RETIRE_SUCCESS))).
Proof.
  unfold Sail.execute. reflexivity.
Qed.

Lemma execute_class_D_shape (rs1 : freg_id) (rd : reg_id) :
  Sail.execute (ST.F_UN_X_TYPE_D (ST.Fregidx rs1, ST.Regidx rd, ST.FCLASS_D)) =
  ST.Defs.bind (Sail.rF_or_X_D (ST.Fregidx rs1)) (fun x =>
  ST.Defs.bind (Sail.float_classify x) (fun cls =>
  ST.Defs.bind0 (Sail.wX_bits (ST.Regidx rd)
    (Sail.zero_extend' 64 (Sail.float_class_onehot_bits_forwards cls)))
    (ST.returnM Sail.RETIRE_SUCCESS))).
Proof.
  unfold Sail.execute. reflexivity.
Qed.

Theorem execute_FCLASS_S_agrees
  fallback h s rd rs1
  (Hx : R_xregs h s)
  (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_TYPE_X_S (ST.Fregidx rs1, ST.Regidx rd,
        ST.FCLASS_S)))
      s Sail.RETIRE_SUCCESS
      (sail_xwrite s rd (eval_fclass32 (unbox_f32 (sail_fread s rs1)))) tr /\
    @eval_fp_to_int_instr SailFloatOps h (I_FClass Fp32 rd rs1) =
      Some (fflag_NONE, eval_fclass32 (unbox_f32 (sail_fread s rs1))) /\
    R_xregs (write_xreg h rd (eval_fclass32 (unbox_f32 (sail_fread s rs1))))
      (sail_xwrite s rd (eval_fclass32 (unbox_f32 (sail_fread s rs1)))) /\
    R_fregs (set_csr (write_xreg h rd (eval_fclass32 (unbox_f32 (sail_fread s rs1))))
      (accrue_fflags (hart_csr h) fflag_NONE))
      (sail_xwrite s rd (eval_fclass32 (unbox_f32 (sail_fread s rs1)))) /\
    R_fcsr (hart_csr (set_csr (write_xreg h rd (eval_fclass32 (unbox_f32 (sail_fread s rs1))))
      (accrue_fflags (hart_csr h) fflag_NONE)))
      (sail_xwrite s rd (eval_fclass32 (unbox_f32 (sail_fread s rs1)))).
Proof.
  destruct (f32_classify_eval (unbox_f32 (sail_fread s rs1))) as
    [cls [Hcl Hone]].
  destruct (fp_rF_S_runs fallback s rs1) as [t1 H1].
  destruct (sail_wX_bits_runs fallback s rd
    (eval_fclass32 (unbox_f32 (sail_fread s rs1)))) as [tw Hw].
  eexists.
  split.
  - rewrite execute_class_S_shape, rF_or_X_S_shape.
    eapply sail_run_bind; [exact H1 |].
    cbn beta.
    rewrite Hcl.
    cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
    rewrite Hone.
    eapply fp_sail_run_bind0.
    + exact Hw.
    + cbn. constructor.
  - split.
    + apply fp_eval_class_S_pair. exact Hrf.
    + split.
      * apply R_xregs_write. exact Hx.
      * split.
        -- apply R_fregs_xwrite. exact Hrf.
        -- apply R_fcsr_xwrite_none. exact Hfcsr.
Qed.

Theorem execute_FCLASS_D_agrees
  fallback h s rd rs1
  (Hx : R_xregs h s)
  (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_X_TYPE_D (ST.Fregidx rs1, ST.Regidx rd,
        ST.FCLASS_D)))
      s Sail.RETIRE_SUCCESS
      (sail_xwrite s rd (eval_fclass64 (sail_fread s rs1))) tr /\
    @eval_fp_to_int_instr SailFloatOps h (I_FClass Fp64 rd rs1) =
      Some (fflag_NONE, eval_fclass64 (sail_fread s rs1)) /\
    R_xregs (write_xreg h rd (eval_fclass64 (sail_fread s rs1)))
      (sail_xwrite s rd (eval_fclass64 (sail_fread s rs1))) /\
    R_fregs (set_csr (write_xreg h rd (eval_fclass64 (sail_fread s rs1)))
      (accrue_fflags (hart_csr h) fflag_NONE))
      (sail_xwrite s rd (eval_fclass64 (sail_fread s rs1))) /\
    R_fcsr (hart_csr (set_csr (write_xreg h rd (eval_fclass64 (sail_fread s rs1)))
      (accrue_fflags (hart_csr h) fflag_NONE)))
      (sail_xwrite s rd (eval_fclass64 (sail_fread s rs1))).
Proof.
  destruct (f64_classify_eval (sail_fread s rs1)) as [cls [Hcl Hone]].
  destruct (fp_rF_D_runs fallback s rs1) as [t1 H1].
  destruct (sail_wX_bits_runs fallback s rd
    (eval_fclass64 (sail_fread s rs1))) as [tw Hw].
  eexists.
  split.
  - rewrite execute_class_D_shape, rF_or_X_D_shape.
    eapply sail_run_bind; [exact H1 |].
    cbn beta.
    rewrite Hcl.
    cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
    rewrite Hone.
    eapply fp_sail_run_bind0.
    + exact Hw.
    + cbn. constructor.
  - split.
    + apply fp_eval_class_D_pair. exact Hrf.
    + split.
      * apply R_xregs_write. exact Hx.
      * split.
        -- apply R_fregs_xwrite. exact Hrf.
        -- apply R_fcsr_xwrite_none. exact Hfcsr.
Qed.

Corollary execute_FEQ_S_agrees
  fallback h s rd rs1 rs2 fl0 b0
  (Hx : R_xregs h s) (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : fp_sail_cmp_S FpEQ
    (unbox_f32 (sail_fread s rs1)) (unbox_f32 (sail_fread s rs2)) = (fl0, b0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_BIN_TYPE_X_S (ST.Fregidx rs2, ST.Fregidx rs1,
        ST.Regidx rd, ST.FEQ_S)))
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)) tr /\
    @eval_fp_to_int_instr SailFloatOps h (I_FCmp Fp32 FpEQ rd rs1 rs2) =
      Some (fl0, bool_to_bv 64 b0) /\
    R_xregs (write_xreg h rd (bool_to_bv 64 b0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)) /\
    R_fregs (set_csr (write_xreg h rd (bool_to_bv 64 b0))
      (accrue_fflags (hart_csr h) fl0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)) /\
    R_fcsr (hart_csr (set_csr (write_xreg h rd (bool_to_bv 64 b0))
      (accrue_fflags (hart_csr h) fl0)))
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)).
Proof.
  apply (execute_FCmp_S_agrees fallback h s rd rs1 rs2 FpEQ fl0 b0
    Hx Hrf Hfcsr Hvirt Eb).
Qed.

Corollary execute_FLT_S_agrees
  fallback h s rd rs1 rs2 fl0 b0
  (Hx : R_xregs h s) (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : fp_sail_cmp_S FpLT
    (unbox_f32 (sail_fread s rs1)) (unbox_f32 (sail_fread s rs2)) = (fl0, b0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_BIN_TYPE_X_S (ST.Fregidx rs2, ST.Fregidx rs1,
        ST.Regidx rd, ST.FLT_S)))
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)) tr /\
    @eval_fp_to_int_instr SailFloatOps h (I_FCmp Fp32 FpLT rd rs1 rs2) =
      Some (fl0, bool_to_bv 64 b0) /\
    R_xregs (write_xreg h rd (bool_to_bv 64 b0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)) /\
    R_fregs (set_csr (write_xreg h rd (bool_to_bv 64 b0))
      (accrue_fflags (hart_csr h) fl0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)) /\
    R_fcsr (hart_csr (set_csr (write_xreg h rd (bool_to_bv 64 b0))
      (accrue_fflags (hart_csr h) fl0)))
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)).
Proof.
  apply (execute_FCmp_S_agrees fallback h s rd rs1 rs2 FpLT fl0 b0
    Hx Hrf Hfcsr Hvirt Eb).
Qed.

Corollary execute_FLE_S_agrees
  fallback h s rd rs1 rs2 fl0 b0
  (Hx : R_xregs h s) (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : fp_sail_cmp_S FpLE
    (unbox_f32 (sail_fread s rs1)) (unbox_f32 (sail_fread s rs2)) = (fl0, b0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_BIN_TYPE_X_S (ST.Fregidx rs2, ST.Fregidx rs1,
        ST.Regidx rd, ST.FLE_S)))
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)) tr /\
    @eval_fp_to_int_instr SailFloatOps h (I_FCmp Fp32 FpLE rd rs1 rs2) =
      Some (fl0, bool_to_bv 64 b0) /\
    R_xregs (write_xreg h rd (bool_to_bv 64 b0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)) /\
    R_fregs (set_csr (write_xreg h rd (bool_to_bv 64 b0))
      (accrue_fflags (hart_csr h) fl0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)) /\
    R_fcsr (hart_csr (set_csr (write_xreg h rd (bool_to_bv 64 b0))
      (accrue_fflags (hart_csr h) fl0)))
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)).
Proof.
  apply (execute_FCmp_S_agrees fallback h s rd rs1 rs2 FpLE fl0 b0
    Hx Hrf Hfcsr Hvirt Eb).
Qed.

Corollary execute_FEQ_D_agrees
  fallback h s rd rs1 rs2 fl0 b0
  (Hx : R_xregs h s) (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : fp_sail_cmp_D FpEQ (sail_fread s rs1) (sail_fread s rs2) = (fl0, b0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_BIN_X_TYPE_D (ST.Fregidx rs2, ST.Fregidx rs1,
        ST.Regidx rd, ST.FEQ_D)))
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)) tr /\
    @eval_fp_to_int_instr SailFloatOps h (I_FCmp Fp64 FpEQ rd rs1 rs2) =
      Some (fl0, bool_to_bv 64 b0) /\
    R_xregs (write_xreg h rd (bool_to_bv 64 b0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)) /\
    R_fregs (set_csr (write_xreg h rd (bool_to_bv 64 b0))
      (accrue_fflags (hart_csr h) fl0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)) /\
    R_fcsr (hart_csr (set_csr (write_xreg h rd (bool_to_bv 64 b0))
      (accrue_fflags (hart_csr h) fl0)))
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)).
Proof.
  apply (execute_FCmp_D_agrees fallback h s rd rs1 rs2 FpEQ fl0 b0
    Hx Hrf Hfcsr Hvirt Eb).
Qed.

Corollary execute_FLT_D_agrees
  fallback h s rd rs1 rs2 fl0 b0
  (Hx : R_xregs h s) (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : fp_sail_cmp_D FpLT (sail_fread s rs1) (sail_fread s rs2) = (fl0, b0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_BIN_X_TYPE_D (ST.Fregidx rs2, ST.Fregidx rs1,
        ST.Regidx rd, ST.FLT_D)))
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)) tr /\
    @eval_fp_to_int_instr SailFloatOps h (I_FCmp Fp64 FpLT rd rs1 rs2) =
      Some (fl0, bool_to_bv 64 b0) /\
    R_xregs (write_xreg h rd (bool_to_bv 64 b0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)) /\
    R_fregs (set_csr (write_xreg h rd (bool_to_bv 64 b0))
      (accrue_fflags (hart_csr h) fl0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)) /\
    R_fcsr (hart_csr (set_csr (write_xreg h rd (bool_to_bv 64 b0))
      (accrue_fflags (hart_csr h) fl0)))
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)).
Proof.
  apply (execute_FCmp_D_agrees fallback h s rd rs1 rs2 FpLT fl0 b0
    Hx Hrf Hfcsr Hvirt Eb).
Qed.

Corollary execute_FLE_D_agrees
  fallback h s rd rs1 rs2 fl0 b0
  (Hx : R_xregs h s) (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : fp_sail_cmp_D FpLE (sail_fread s rs1) (sail_fread s rs2) = (fl0, b0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_BIN_X_TYPE_D (ST.Fregidx rs2, ST.Fregidx rs1,
        ST.Regidx rd, ST.FLE_D)))
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)) tr /\
    @eval_fp_to_int_instr SailFloatOps h (I_FCmp Fp64 FpLE rd rs1 rs2) =
      Some (fl0, bool_to_bv 64 b0) /\
    R_xregs (write_xreg h rd (bool_to_bv 64 b0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)) /\
    R_fregs (set_csr (write_xreg h rd (bool_to_bv 64 b0))
      (accrue_fflags (hart_csr h) fl0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)) /\
    R_fcsr (hart_csr (set_csr (write_xreg h rd (bool_to_bv 64 b0))
      (accrue_fflags (hart_csr h) fl0)))
      (sail_xwrite (fp_accrue_fflags s fl0) rd (bool_to_bv 64 b0)).
Proof.
  apply (execute_FCmp_D_agrees fallback h s rd rs1 rs2 FpLE fl0 b0
    Hx Hrf Hfcsr Hvirt Eb).
Qed.
