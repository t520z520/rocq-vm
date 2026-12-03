From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions bitvector.tactics numbers.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge HartStateEquiv
  SailPostlude Bitfield SailWordOps FloatEquiv_Freg FloatEquiv_Dirty FloatEquiv_Rel
  FloatEquiv_Op.

Module ST := HartStateEquiv.ST.
Module Sail := sail_riscv.
Open Scope Z_scope.

Lemma bit31_decomp (u : Z) (Hu0 : 0 <= u) (Hu : u < 2 ^ 32) :
  u = u mod 2 ^ 31 + (if Z.testbit u 31 then 2 ^ 31 else 0).
Proof.
  destruct (Z.testbit u 31) eqn:Hb.
  - apply (proj1 (Z.testbit_true u 31 ltac:(lia))) in Hb.
    Z.div_mod_to_equations. lia.
  - apply (proj1 (Z.testbit_false u 31 ltac:(lia))) in Hb.
    Z.div_mod_to_equations. lia.
Qed.

Lemma land_bit31 (u : Z) (Hu0 : 0 <= u) (Hu : u < 2 ^ 32) :
  Z.land u (2 ^ 31) = (if Z.testbit u 31 then 2 ^ 31 else 0).
Proof.
  apply Z.bits_inj_iff'; intros k Hk.
  rewrite Z.land_spec.
  rewrite (Z.pow2_bits_eqb 31 k ltac:(lia)).
  destruct (Z_lt_ge_dec k 31) as [Hlt|Hge].
  - replace (31 =? k) with false by (symmetry; apply Z.eqb_neq; lia).
    cbn [andb].
    destruct (Z.testbit u 31).
    + rewrite (Z.pow2_bits_false 31 k) by lia. rewrite Bool.andb_false_r. reflexivity.
    + rewrite Bool.andb_false_r, Z.bits_0. reflexivity.
  - destruct (Z.eq_dec k 31) as [->|Hne].
    + replace (31 =? 31) with true by reflexivity. cbn [andb].
      destruct (Z.testbit u 31).
      * rewrite Bool.andb_true_r, Z.pow2_bits_true by lia. reflexivity.
      * rewrite Bool.andb_true_r, Z.bits_0. reflexivity.
    + assert (Hk32 : 32 <= k) by lia.
      replace (31 =? k) with false by (symmetry; apply Z.eqb_neq; lia).
      cbn [andb].
      assert (Hbit : Z.testbit u k = false).
      { apply (proj1 (Z.bounded_iff_bits_nonneg 32 u ltac:(lia) ltac:(lia)) Hu k Hk32). }
      destruct (Z.testbit u 31).
      * rewrite (Z.pow2_bits_false 31 k) by lia. rewrite Hbit. reflexivity.
      * rewrite Hbit, Z.bits_0. reflexivity.
Qed.

Lemma lnot_land_bit31 (u : Z) (Hu0 : 0 <= u) (Hu : u < 2 ^ 32) :
  Z.land u (Z.lnot (2 ^ 31)) = u mod 2 ^ 31.
Proof.
  apply Z.bits_inj_iff'; intros k Hk.
  rewrite Z.land_spec, Z.lnot_spec by lia.
  rewrite (Z.pow2_bits_eqb 31 k ltac:(lia)).
  destruct (Z_lt_ge_dec k 31) as [Hlt|Hge].
  - replace (31 =? k) with false by (symmetry; apply Z.eqb_neq; lia).
    cbn [andb negb].
    rewrite Z.mod_pow2_bits_low by lia. rewrite Bool.andb_true_r. reflexivity.
  - assert (Hk31 : 31 <= k) by lia.
    rewrite Z.mod_pow2_bits_high by lia.
    destruct (Z.eq_dec k 31) as [->|Hne].
    + replace (31 =? 31) with true by reflexivity. cbn [andb negb].
      rewrite Bool.andb_false_r. reflexivity.
    + assert (Hk32 : 32 <= k) by lia.
      replace (31 =? k) with false by (symmetry; apply Z.eqb_neq; lia).
      assert (Hbit : Z.testbit u k = false).
      { apply (proj1 (Z.bounded_iff_bits_nonneg 32 u ltac:(lia) ltac:(lia)) Hu k Hk32). }
      rewrite Hbit. cbn [andb negb]. reflexivity.
Qed.

Lemma lor_bit31 (u : Z) (Hu0 : 0 <= u) (Hu : u < 2 ^ 32) :
  Z.lor u (2 ^ 31) = u mod 2 ^ 31 + 2 ^ 31.
Proof.
  pose proof (bit31_decomp u Hu0 Hu) as Hdec.
  pose proof (land_bit31 u Hu0 Hu) as Hland.
  pose proof (Z.add_lor_land u (2 ^ 31)) as Hadd.
  rewrite Hland in Hadd.
  destruct (Z.testbit u 31).
  - cbn [Z.add] in Hdec. cbn [Z.add] in Hadd.
    assert (Hlor : Z.lor u (2 ^ 31) = u) by lia.
    rewrite Hlor. exact Hdec.
  - cbn [Z.add] in Hdec. cbn [Z.add] in Hadd.
    assert (Hlor : Z.lor u (2 ^ 31) = u + 2 ^ 31) by lia.
    rewrite Hlor. rewrite Hdec at 1. lia.
Qed.

Lemma bv_set_bit_unsigned32 (x : bv 32) (b : bool) :
  bv_unsigned (bv_set_bit x 31 b) =
    bv_unsigned x mod 2 ^ 31 + (if b then 2 ^ 31 else 0).
Proof.
  unfold bv_set_bit.
  destruct b.
  - rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.sub].
    change (1 ≪ 31) with (2 ^ 31).
    pose proof (bv_unsigned_in_range 32 x) as Hx.
    change (bv_modulus 32) with (2 ^ 32) in Hx.
    rewrite lor_bit31 by lia.
    rewrite Z.mod_small by lia. reflexivity.
  - rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.sub].
    change (1 ≪ 31) with (2 ^ 31).
    pose proof (bv_unsigned_in_range 32 x) as Hx.
    change (bv_modulus 32) with (2 ^ 32) in Hx.
    rewrite lnot_land_bit31 by lia.
    rewrite Z.mod_small by lia. lia.
Qed.

Local Ltac solve_subrange :=
  unfold subrange_vec_dec;
  rewrite autocast_refl;
  unfold to_word_idx;
  rewrite MachineWord.cast_idx_refl;
  reflexivity.

Lemma sail_exp_23 (x : mword 32) :
  subrange_vec_dec x 30 23 = bv_extract 23 8 x.
Proof. solve_subrange. Qed.

Lemma sail_mant_0 (x : mword 32) :
  subrange_vec_dec x 22 0 = bv_extract 0 23 x.
Proof. solve_subrange. Qed.

Lemma concat_vec_1_31 (u : mword 1) (v : mword 31) :
  concat_vec u v = bv_concat (1 + 31) u v.
Proof.
  unfold concat_vec. rewrite autocast_refl.
  unfold to_word_idx, MachineWord.concat.
  rewrite MachineWord.cast_idx_refl. reflexivity.
Qed.

Lemma concat_vec_8_23 (u : mword 8) (v : mword 23) :
  concat_vec u v = bv_concat (8 + 23) u v.
Proof.
  unfold concat_vec. rewrite autocast_refl.
  unfold to_word_idx, MachineWord.concat.
  rewrite MachineWord.cast_idx_refl. reflexivity.
Qed.

Lemma concat31_split (x : bv 32) :
  bv_unsigned (bv_concat 31 (bv_extract 23 8 x) (bv_extract 0 23 x)) =
  bv_unsigned x mod 2 ^ 31.
Proof.
  change (bv_unsigned (bv_concat (8 + 23) (bv_extract 23 8 x) (bv_extract 0 23 x)) =
    bv_unsigned x mod 2 ^ 31).
  rewrite (concat_unsigned_add 8 23 (bv_extract 23 8 x) (bv_extract 0 23 x)).
  rewrite !bv_extract_unsigned.
  cbn [Z.of_N].
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.sub].
  rewrite Z.shiftr_0_r.
  rewrite Z.shiftr_div_pow2 by lia.
  Z.div_mod_to_equations. lia.
Qed.

Lemma split31_arith (x : bv 32) :
  bv_unsigned (bv_extract 23 8 x) * 2 ^ 23 + bv_unsigned (bv_extract 0 23 x) =
  bv_unsigned x mod 2 ^ 31.
Proof.
  rewrite <- concat31_split.
  change (bv_unsigned
    (bv_concat 31 (bv_extract 23 8 x) (bv_extract 0 23 x))) with
    (bv_unsigned (bv_concat (8 + 23) (bv_extract 23 8 x) (bv_extract 0 23 x))).
  rewrite (concat_unsigned_add 8 23 (bv_extract 23 8 x) (bv_extract 0 23 x)).
  cbn [Z.of_N]. reflexivity.
Qed.

Lemma fmake_sign_low (x : mword 32) (b : bool) :
  Sail.fmake_S (bool_to_bv 1 b) (subrange_vec_dec x 30 23) (subrange_vec_dec x 22 0)
  = bv_set_bit x 31 b.
Proof.
  rewrite sail_exp_23, sail_mant_0.
  unfold Sail.fmake_S.
  rewrite concat_vec_8_23, concat_vec_1_31.
  apply bv_eq.
  rewrite (concat_unsigned_add (MachineWord.Z_idx 1) (MachineWord.Z_idx 31)).
  rewrite (concat_unsigned_add (MachineWord.Z_idx 8) (MachineWord.Z_idx 23)).
  rewrite bv_set_bit_unsigned32.
  rewrite bool_to_bv_unsigned.
  rewrite split31_arith.
  cbn [Z.of_N MachineWord.Z_idx Z.to_N Z.sub].
  destruct b; cbn [Z.add Z.mul bool_to_Z]; lia.
  - discriminate.
Qed.

(* 64-bit (double precision) sign manipulation. *)

Lemma bit63_decomp (u : Z) (Hu0 : 0 <= u) (Hu : u < 2 ^ 64) :
  u = u mod 2 ^ 63 + (if Z.testbit u 63 then 2 ^ 63 else 0).
Proof.
  destruct (Z.testbit u 63) eqn:Hb.
  - apply (proj1 (Z.testbit_true u 63 ltac:(lia))) in Hb.
    Z.div_mod_to_equations. lia.
  - apply (proj1 (Z.testbit_false u 63 ltac:(lia))) in Hb.
    Z.div_mod_to_equations. lia.
Qed.

Lemma land_bit63 (u : Z) (Hu0 : 0 <= u) (Hu : u < 2 ^ 64) :
  Z.land u (2 ^ 63) = (if Z.testbit u 63 then 2 ^ 63 else 0).
Proof.
  apply Z.bits_inj_iff'; intros k Hk.
  rewrite Z.land_spec.
  rewrite (Z.pow2_bits_eqb 63 k ltac:(lia)).
  destruct (Z_lt_ge_dec k 63) as [Hlt|Hge].
  - replace (63 =? k) with false by (symmetry; apply Z.eqb_neq; lia).
    cbn [andb].
    destruct (Z.testbit u 63).
    + rewrite (Z.pow2_bits_false 63 k) by lia. rewrite Bool.andb_false_r. reflexivity.
    + rewrite Bool.andb_false_r, Z.bits_0. reflexivity.
  - destruct (Z.eq_dec k 63) as [->|Hne].
    + replace (63 =? 63) with true by reflexivity. cbn [andb].
      destruct (Z.testbit u 63).
      * rewrite Bool.andb_true_r, Z.pow2_bits_true by lia. reflexivity.
      * rewrite Bool.andb_true_r, Z.bits_0. reflexivity.
    + assert (Hk64 : 64 <= k) by lia.
      replace (63 =? k) with false by (symmetry; apply Z.eqb_neq; lia).
      cbn [andb].
      assert (Hbit : Z.testbit u k = false).
      { apply (proj1 (Z.bounded_iff_bits_nonneg 64 u ltac:(lia) ltac:(lia)) Hu k Hk64). }
      destruct (Z.testbit u 63).
      * rewrite (Z.pow2_bits_false 63 k) by lia. rewrite Hbit. reflexivity.
      * rewrite Hbit, Z.bits_0. reflexivity.
Qed.

Lemma lnot_land_bit63 (u : Z) (Hu0 : 0 <= u) (Hu : u < 2 ^ 64) :
  Z.land u (Z.lnot (2 ^ 63)) = u mod 2 ^ 63.
Proof.
  apply Z.bits_inj_iff'; intros k Hk.
  rewrite Z.land_spec, Z.lnot_spec by lia.
  rewrite (Z.pow2_bits_eqb 63 k ltac:(lia)).
  destruct (Z_lt_ge_dec k 63) as [Hlt|Hge].
  - replace (63 =? k) with false by (symmetry; apply Z.eqb_neq; lia).
    cbn [andb negb].
    rewrite Z.mod_pow2_bits_low by lia. rewrite Bool.andb_true_r. reflexivity.
  - assert (Hk63 : 63 <= k) by lia.
    rewrite Z.mod_pow2_bits_high by lia.
    destruct (Z.eq_dec k 63) as [->|Hne].
    + replace (63 =? 63) with true by reflexivity. cbn [andb negb].
      rewrite Bool.andb_false_r. reflexivity.
    + assert (Hk64 : 64 <= k) by lia.
      replace (63 =? k) with false by (symmetry; apply Z.eqb_neq; lia).
      assert (Hbit : Z.testbit u k = false).
      { apply (proj1 (Z.bounded_iff_bits_nonneg 64 u ltac:(lia) ltac:(lia)) Hu k Hk64). }
      rewrite Hbit. cbn [andb negb]. reflexivity.
Qed.

Lemma lor_bit63 (u : Z) (Hu0 : 0 <= u) (Hu : u < 2 ^ 64) :
  Z.lor u (2 ^ 63) = u mod 2 ^ 63 + 2 ^ 63.
Proof.
  pose proof (bit63_decomp u Hu0 Hu) as Hdec.
  pose proof (land_bit63 u Hu0 Hu) as Hland.
  pose proof (Z.add_lor_land u (2 ^ 63)) as Hadd.
  rewrite Hland in Hadd.
  destruct (Z.testbit u 63).
  - cbn [Z.add] in Hdec. cbn [Z.add] in Hadd.
    assert (Hlor : Z.lor u (2 ^ 63) = u) by lia.
    rewrite Hlor. exact Hdec.
  - cbn [Z.add] in Hdec. cbn [Z.add] in Hadd.
    assert (Hlor : Z.lor u (2 ^ 63) = u + 2 ^ 63) by lia.
    rewrite Hlor. rewrite Hdec at 1. lia.
Qed.

Lemma bv_set_bit_unsigned64 (x : bv 64) (b : bool) :
  bv_unsigned (bv_set_bit x 63 b) =
    bv_unsigned x mod 2 ^ 63 + (if b then 2 ^ 63 else 0).
Proof.
  unfold bv_set_bit.
  destruct b.
  - rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.sub].
    change (1 ≪ 63) with (2 ^ 63).
    pose proof (bv_unsigned_in_range 64 x) as Hx.
    change (bv_modulus 64) with (2 ^ 64) in Hx.
    rewrite lor_bit63 by lia.
    rewrite Z.mod_small by lia. reflexivity.
  - rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.sub].
    change (1 ≪ 63) with (2 ^ 63).
    pose proof (bv_unsigned_in_range 64 x) as Hx.
    change (bv_modulus 64) with (2 ^ 64) in Hx.
    rewrite lnot_land_bit63 by lia.
    rewrite Z.mod_small by lia. lia.
Qed.

Lemma sail_exp_52 (x : mword 64) :
  subrange_vec_dec x 62 52 = bv_extract 52 11 x.
Proof. solve_subrange. Qed.

Lemma sail_mant_51_0 (x : mword 64) :
  subrange_vec_dec x 51 0 = bv_extract 0 52 x.
Proof. solve_subrange. Qed.

Lemma concat_vec_1_63 (u : mword 1) (v : mword 63) :
  concat_vec u v = bv_concat (1 + 63) u v.
Proof.
  unfold concat_vec. rewrite autocast_refl.
  unfold to_word_idx, MachineWord.concat.
  rewrite MachineWord.cast_idx_refl. reflexivity.
Qed.

Lemma concat_vec_11_52 (u : mword 11) (v : mword 52) :
  concat_vec u v = bv_concat (11 + 52) u v.
Proof.
  unfold concat_vec. rewrite autocast_refl.
  unfold to_word_idx, MachineWord.concat.
  rewrite MachineWord.cast_idx_refl. reflexivity.
Qed.

Lemma concat63_split (x : bv 64) :
  bv_unsigned (bv_concat 63 (bv_extract 52 11 x) (bv_extract 0 52 x)) =
  bv_unsigned x mod 2 ^ 63.
Proof.
  change (bv_unsigned (bv_concat (11 + 52) (bv_extract 52 11 x) (bv_extract 0 52 x)) =
    bv_unsigned x mod 2 ^ 63).
  rewrite (concat_unsigned_add 11 52 (bv_extract 52 11 x) (bv_extract 0 52 x)).
  rewrite !bv_extract_unsigned.
  cbn [Z.of_N].
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.sub].
  rewrite Z.shiftr_0_r.
  rewrite Z.shiftr_div_pow2 by lia.
  Z.div_mod_to_equations. lia.
Qed.

Lemma split63_arith (x : bv 64) :
  bv_unsigned (bv_extract 52 11 x) * 2 ^ 52 + bv_unsigned (bv_extract 0 52 x) =
  bv_unsigned x mod 2 ^ 63.
Proof.
  rewrite <- concat63_split.
  change (bv_unsigned
    (bv_concat 63 (bv_extract 52 11 x) (bv_extract 0 52 x))) with
    (bv_unsigned (bv_concat (11 + 52) (bv_extract 52 11 x) (bv_extract 0 52 x))).
  rewrite (concat_unsigned_add 11 52 (bv_extract 52 11 x) (bv_extract 0 52 x)).
  cbn [Z.of_N]. reflexivity.
Qed.

Lemma fmake_sign_low64 (x : mword 64) (b : bool) :
  Sail.fmake_D (bool_to_bv 1 b) (subrange_vec_dec x 62 52) (subrange_vec_dec x 51 0)
  = bv_set_bit x 63 b.
Proof.
  rewrite sail_exp_52, sail_mant_51_0.
  unfold Sail.fmake_D.
  rewrite concat_vec_11_52, concat_vec_1_63.
  apply bv_eq.
  rewrite (concat_unsigned_add (MachineWord.Z_idx 1) (MachineWord.Z_idx 63)).
  rewrite (concat_unsigned_add (MachineWord.Z_idx 11) (MachineWord.Z_idx 52)).
  rewrite bv_set_bit_unsigned64.
  rewrite bool_to_bv_unsigned.
  rewrite split63_arith.
  cbn [Z.of_N MachineWord.Z_idx Z.to_N Z.sub].
  destruct b; cbn [Z.add Z.mul bool_to_Z]; lia.
  - discriminate.
Qed.

Lemma extract1_bool {n : N} (x : bv n) (i : N) (Hi : (i < n)%N) :
  bv_extract i 1 x = bool_to_bv 1 (bv_bit x i).
Proof.
  apply bv_eq.
  rewrite bv_extract_unsigned, bool_to_bv_unsigned.
  unfold bv_bit.
  rewrite Z.shiftr_div_pow2 by (apply (proj1 (N2Z.inj_lt i n)) in Hi; cbn in Hi; lia).
  destruct (Z.testbit (bv_unsigned x) (Z.of_N i)) eqn:Hb.
  - cbn [bool_to_Z]. unfold bv_wrap, bv_modulus. cbn [Z.of_N].
    change (2 ^ 1) with 2.
    apply (proj1 (Z.testbit_true (bv_unsigned x) (Z.of_N i) ltac:(lia))) in Hb.
    exact Hb.
  - cbn [bool_to_Z]. unfold bv_wrap, bv_modulus. cbn [Z.of_N].
    change (2 ^ 1) with 2.
    apply (proj1 (Z.testbit_false (bv_unsigned x) (Z.of_N i) ltac:(lia))) in Hb.
    exact Hb.
  - discriminate.
Qed.


Lemma sail_sign_31_word (x : mword 32) :
  subrange_vec_dec x 31 31 = bool_to_bv 1 (bv_bit x 31).
Proof.
  change (bv_extract 31 1 x = bool_to_bv 1 (bv_bit x 31)).
  apply extract1_bool. vm_compute. reflexivity.
Qed.

Lemma sail_sign_63_word (x : mword 64) :
  subrange_vec_dec x 63 63 = bool_to_bv 1 (bv_bit x 63).
Proof.
  change (bv_extract 63 1 x = bool_to_bv 1 (bv_bit x 63)).
  apply extract1_bool. vm_compute. reflexivity.
Qed.

Lemma xor_vec_true_bool (b : bool) :
  xor_vec ('b"1") (bool_to_bv 1 b) = bool_to_bv 1 (negb b).
Proof.
  apply bv_eq.
  unfold xor_vec, word_binop, MachineWord.xor.
  rewrite bv_xor_unsigned, !bool_to_bv_unsigned.
  destruct b; vm_compute; reflexivity.
  all: try discriminate.
Qed.

Lemma xor_vec_bool_bool (a b : bool) :
  xor_vec (n := 1) (bool_to_bv 1 a) (bool_to_bv 1 b) = bool_to_bv 1 (xorb a b).
Proof.
  apply bv_eq.
  unfold xor_vec, word_binop, MachineWord.xor.
  rewrite bv_xor_unsigned, !bool_to_bv_unsigned.
  destruct a, b; vm_compute; reflexivity.
  all: try discriminate.
Qed.

Definition fp_sail_sgnj_S (op : FpSgnjOp) (x y : mword 32) :
    fp_flags * mword 32 :=
  match op with
  | FpSGNJ =>
      let '(s1, e1, m1) := Sail.fsplit_S x in
      let '(s2, e2, m2) := Sail.fsplit_S y in
      (fflag_NONE, Sail.fmake_S s2 e1 m1)
  | FpSGNJN =>
      let '(s1, e1, m1) := Sail.fsplit_S x in
      let '(s2, e2, m2) := Sail.fsplit_S y in
      (fflag_NONE, Sail.fmake_S (xor_vec ('b"1") s2) e1 m1)
  | FpSGNJX =>
      let '(s1, e1, m1) := Sail.fsplit_S x in
      let '(s2, e2, m2) := Sail.fsplit_S y in
      (fflag_NONE, Sail.fmake_S (xor_vec s1 s2) e1 m1)
  end.

Definition fp_sail_sgnj_D (op : FpSgnjOp) (x y : mword 64) :
    fp_flags * mword 64 :=
  match op with
  | FpSGNJ =>
      let '(s1, e1, m1) := Sail.fsplit_D x in
      let '(s2, e2, m2) := Sail.fsplit_D y in
      (fflag_NONE, Sail.fmake_D s2 e1 m1)
  | FpSGNJN =>
      let '(s1, e1, m1) := Sail.fsplit_D x in
      let '(s2, e2, m2) := Sail.fsplit_D y in
      (fflag_NONE, Sail.fmake_D (xor_vec ('b"1") s2) e1 m1)
  | FpSGNJX =>
      let '(s1, e1, m1) := Sail.fsplit_D x in
      let '(s2, e2, m2) := Sail.fsplit_D y in
      (fflag_NONE, Sail.fmake_D (xor_vec s1 s2) e1 m1)
  end.

Lemma fp_sail_sgnj_S_eq_eval (op : FpSgnjOp) (x y : mword 32) :
  fp_sail_sgnj_S op x y = (fflag_NONE, eval_fsgnj32 op x y).
Proof.
  destruct op; cbn [fp_sail_sgnj_S Sail.fsplit_S].
  all: unfold eval_fsgnj32.
  all: unfold f32_sign.
  - rewrite sail_sign_31_word.
    apply f_equal2; [reflexivity|].
    apply fmake_sign_low.
  - rewrite sail_sign_31_word, xor_vec_true_bool.
    apply f_equal2; [reflexivity|].
    apply fmake_sign_low.
  - rewrite !sail_sign_31_word, xor_vec_bool_bool.
    apply f_equal2; [reflexivity|].
    apply fmake_sign_low.
Qed.

Lemma fp_sail_sgnj_D_eq_eval (op : FpSgnjOp) (x y : mword 64) :
  fp_sail_sgnj_D op x y = (fflag_NONE, eval_fsgnj64 op x y).
Proof.
  destruct op; cbn [fp_sail_sgnj_D Sail.fsplit_D].
  all: unfold eval_fsgnj64.
  all: unfold f64_sign.
  - rewrite sail_sign_63_word.
    apply f_equal2; [reflexivity|].
    apply fmake_sign_low64.
  - rewrite sail_sign_63_word, xor_vec_true_bool.
    apply f_equal2; [reflexivity|].
    apply fmake_sign_low64.
  - rewrite !sail_sign_63_word, xor_vec_bool_bool.
    apply f_equal2; [reflexivity|].
    apply fmake_sign_low64.
Qed.

(** ** Instruction-body equivalence *)

Definition fp_sail_op_S (op : FpSgnjOp) : ST.f_bin_op_f_S :=
  match op with
  | FpSGNJ => ST.FSGNJ_S
  | FpSGNJN => ST.FSGNJN_S
  | FpSGNJX => ST.FSGNJX_S
  end.

Definition fp_sail_op_D (op : FpSgnjOp) : ST.f_bin_f_op_D :=
  match op with
  | FpSGNJ => ST.FSGNJ_D
  | FpSGNJN => ST.FSGNJN_D
  | FpSGNJX => ST.FSGNJX_D
  end.

Lemma execute_S_dispatch (rs1 rs2 rd : freg_id) (op : FpSgnjOp) :
  Sail.execute (ST.F_BIN_TYPE_F_S (ST.Fregidx rs2, ST.Fregidx rs1,
    ST.Fregidx rd, fp_sail_op_S op)) =
  Sail.execute_F_BIN_TYPE_F_S (ST.Fregidx rs2) (ST.Fregidx rs1)
    (ST.Fregidx rd) (fp_sail_op_S op).
Proof. reflexivity. Qed.

Lemma execute_S_shape (rs1 rs2 rd : freg_id) (op : FpSgnjOp) :
  Sail.execute (ST.F_BIN_TYPE_F_S (ST.Fregidx rs2, ST.Fregidx rs1,
    ST.Fregidx rd, fp_sail_op_S op)) =
  ST.Defs.bind (Sail.rF_or_X_S (ST.Fregidx rs1)) (fun x =>
  ST.Defs.bind (Sail.rF_or_X_S (ST.Fregidx rs2)) (fun y =>
    let '(fl, r) := fp_sail_sgnj_S op x y in
    ST.Defs.bind0 (Sail.wF_or_X_S (ST.Fregidx rd) r)
      (ST.returnM Sail.RETIRE_SUCCESS))).
Proof.
  rewrite execute_S_dispatch.
  unfold Sail.execute_F_BIN_TYPE_F_S.
  destruct op; reflexivity.
Qed.

Lemma execute_D_dispatch (rs1 rs2 rd : freg_id) (op : FpSgnjOp) :
  Sail.execute (ST.F_BIN_F_TYPE_D (ST.Fregidx rs2, ST.Fregidx rs1,
    ST.Fregidx rd, fp_sail_op_D op)) =
  Sail.execute_F_BIN_F_TYPE_D (ST.Fregidx rs2) (ST.Fregidx rs1)
    (ST.Fregidx rd) (fp_sail_op_D op).
Proof. reflexivity. Qed.

Lemma execute_D_shape (rs1 rs2 rd : freg_id) (op : FpSgnjOp) :
  Sail.execute (ST.F_BIN_F_TYPE_D (ST.Fregidx rs2, ST.Fregidx rs1,
    ST.Fregidx rd, fp_sail_op_D op)) =
  ST.Defs.bind (Sail.rF_or_X_D (ST.Fregidx rs1)) (fun x =>
  ST.Defs.bind (Sail.rF_or_X_D (ST.Fregidx rs2)) (fun y =>
    let '(fl, r) := fp_sail_sgnj_D op x y in
    ST.Defs.bind0 (Sail.wF_or_X_D (ST.Fregidx rd) r)
      (ST.returnM Sail.RETIRE_SUCCESS))).
Proof.
  rewrite execute_D_dispatch.
  unfold Sail.execute_F_BIN_F_TYPE_D.
  destruct op; reflexivity.
Qed.

Lemma fp_eval_Sgnj_S_pair h s rd rs1 rs2 op r0
    (Hrf : R_fregs h s)
    (Eb : fp_sail_sgnj_S op
      (unbox_f32 (sail_fread s rs1)) (unbox_f32 (sail_fread s rs2)) =
      (fflag_NONE, r0)) :
  @eval_fp_arith_instr SailFloatOps h
    (I_FSgnj Fp32 op rd rs1 rs2) = Some (fflag_NONE, box_f32 r0).
Proof.
  pose proof (fp_sail_sgnj_S_eq_eval op
    (unbox_f32 (sail_fread s rs1)) (unbox_f32 (sail_fread s rs2))) as Heq.
  rewrite Heq in Eb. injection Eb as Hr0. subst r0.
  cbn [eval_fp_arith_instr].
  unfold read_freg.
  rewrite (Hrf rs1), (Hrf rs2). reflexivity.
Qed.

Lemma fp_eval_Sgnj_D_pair h s rd rs1 rs2 op r0
    (Hrf : R_fregs h s)
    (Eb : fp_sail_sgnj_D op (sail_fread s rs1) (sail_fread s rs2) =
      (fflag_NONE, r0)) :
  @eval_fp_arith_instr SailFloatOps h
    (I_FSgnj Fp64 op rd rs1 rs2) = Some (fflag_NONE, r0).
Proof.
  pose proof (fp_sail_sgnj_D_eq_eval op
    (sail_fread s rs1) (sail_fread s rs2)) as Heq.
  rewrite Heq in Eb. injection Eb as Hr0. subst r0.
  cbn [eval_fp_arith_instr].
  unfold read_freg.
  rewrite (Hrf rs1), (Hrf rs2). reflexivity.
Qed.

Lemma R_fcsr_write_freg_only h s rd v
    (H : R_fcsr (hart_csr h) s) :
  R_fcsr (hart_csr (write_freg h rd v))
    (fp_dirty_fd (fp_write_freg s rd v)).
Proof.
  unfold R_fcsr.
  rewrite fp_fcsr_dirty_lookup, fp_fcsr_write_freg.
  change (HartStateEquiv.ST.register_lookup fp_fcsr_reg s =
    csr_fcsr (dirty_fs (hart_csr h))).
  rewrite csr_fcsr_dirty_fs0. exact H.
Qed.

Theorem execute_F_BIN_TYPE_F_S_agrees
  fallback h s rd rs1 rs2 op r0
  (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : fp_sail_sgnj_S op
    (unbox_f32 (sail_fread s rs1)) (unbox_f32 (sail_fread s rs2)) =
    (fflag_NONE, r0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_BIN_TYPE_F_S (ST.Fregidx rs2, ST.Fregidx rs1,
        ST.Fregidx rd, fp_sail_op_S op)))
      s Sail.RETIRE_SUCCESS
      (fp_dirty_fd (fp_write_freg s rd (box_f32 r0))) tr /\
    @eval_fp_arith_instr SailFloatOps h
      (I_FSgnj Fp32 op rd rs1 rs2) = Some (fflag_NONE, box_f32 r0) /\
    R_fregs (write_freg h rd (box_f32 r0))
      (fp_dirty_fd (fp_write_freg s rd (box_f32 r0))) /\
    R_fcsr (hart_csr (write_freg h rd (box_f32 r0)))
      (fp_dirty_fd (fp_write_freg s rd (box_f32 r0))).
Proof.
  destruct (fp_rF_S_runs fallback s rs1) as [t1 H1].
  destruct (fp_rF_S_runs fallback s rs2) as [t2 H2].
  destruct (fp_wF_S_runs fallback s rd r0 Hvirt) as [tw Hw].
  eexists.
  split.
  - rewrite execute_S_shape.
    repeat rewrite rF_or_X_S_shape.
    eapply sail_run_bind with (m := Sail.rF_S (ST.Fregidx rs1)); [exact H1 |].
    cbn beta.
    eapply sail_run_bind with (m := Sail.rF_S (ST.Fregidx rs2)); [exact H2 |].
    cbn beta.
    rewrite Eb.
    cbn beta iota.
    eapply fp_sail_run_bind0.
    + rewrite wF_or_X_S_shape. exact Hw.
    + cbn. constructor.
  - split.
    + apply (fp_eval_Sgnj_S_pair h s rd rs1 rs2 op r0 Hrf Eb).
    + split.
      * apply R_fregs_dirty.
        eapply R_fregs_write. exact Hrf.
      * apply R_fcsr_write_freg_only. exact Hfcsr.
Qed.

Theorem execute_F_BIN_F_TYPE_D_agrees
  fallback h s rd rs1 rs2 op r0
  (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : fp_sail_sgnj_D op (sail_fread s rs1) (sail_fread s rs2) =
    (fflag_NONE, r0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_BIN_F_TYPE_D (ST.Fregidx rs2, ST.Fregidx rs1,
        ST.Fregidx rd, fp_sail_op_D op)))
      s Sail.RETIRE_SUCCESS
      (fp_dirty_fd (fp_write_freg s rd r0)) tr /\
    @eval_fp_arith_instr SailFloatOps h
      (I_FSgnj Fp64 op rd rs1 rs2) = Some (fflag_NONE, r0) /\
    R_fregs (write_freg h rd r0)
      (fp_dirty_fd (fp_write_freg s rd r0)) /\
    R_fcsr (hart_csr (write_freg h rd r0))
      (fp_dirty_fd (fp_write_freg s rd r0)).
Proof.
  destruct (fp_rF_D_runs fallback s rs1) as [t1 H1].
  destruct (fp_rF_D_runs fallback s rs2) as [t2 H2].
  destruct (fp_wF_D_runs fallback s rd r0 Hvirt) as [tw Hw].
  eexists.
  split.
  - rewrite execute_D_shape.
    repeat rewrite rF_or_X_D_shape.
    eapply sail_run_bind with (m := Sail.rF_D (ST.Fregidx rs1)); [exact H1 |].
    cbn beta.
    eapply sail_run_bind with (m := Sail.rF_D (ST.Fregidx rs2)); [exact H2 |].
    cbn beta.
    rewrite Eb.
    cbn beta iota.
    eapply fp_sail_run_bind0.
    + rewrite wF_or_X_D_shape. exact Hw.
    + cbn. constructor.
  - split.
    + apply (fp_eval_Sgnj_D_pair h s rd rs1 rs2 op r0 Hrf Eb).
    + split.
      * apply R_fregs_dirty.
        eapply R_fregs_write. exact Hrf.
      * apply R_fcsr_write_freg_only. exact Hfcsr.
Qed.
