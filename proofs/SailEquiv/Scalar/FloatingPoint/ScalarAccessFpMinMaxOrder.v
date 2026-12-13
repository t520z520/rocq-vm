(** * Concrete quiet comparison choices used by the generated FMIN/FMAX *)
From Stdlib Require Import Bool ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge Bitfield SailByteAssembly
  FloatEquiv_CmpClass FloatEquiv_Sgnj XRegBridge.

Open Scope Z_scope.

Local Lemma lexicographic_complement e1 e2 m1 m2 :
  ((if e1 =? e2 then m1 <=? m2 else e1 <? e2) =
    negb (if e2 =? e1 then m2 <=? m1 else e2 <? e1)) \/ (e1 = e2 /\ m1 = m2).
Proof.
  destruct (Z.eq_dec e1 e2) as [-> | Hne].
  - rewrite Z.eqb_refl. destruct (Z.eq_dec m1 m2) as [-> | Hne].
    + right. auto.
    + left. destruct (Z.leb_spec m1 m2), (Z.leb_spec m2 m1); try lia; reflexivity.
  - left. assert ((e1 =? e2) = false) as Heq by now apply Z.eqb_neq.
    rewrite (Z.eqb_sym e2 e1), Heq.
    destruct (Z.ltb_spec e1 e2), (Z.ltb_spec e2 e1); try lia; reflexivity.
Qed.

Local Lemma reverse_lexicographic_complement e1 e2 m1 m2 :
  ((if e1 =? e2 then m1 >=? m2 else e1 >? e2) =
    negb (if e2 =? e1 then m2 >=? m1 else e2 >? e1)) \/ (e1 = e2 /\ m1 = m2).
Proof.
  rewrite !Z.geb_leb, !Z.gtb_ltb.
  destruct (Z.eq_dec e1 e2) as [-> | Hne].
  - rewrite Z.eqb_refl. destruct (Z.eq_dec m1 m2) as [-> | Hne].
    + right. auto.
    + left. destruct (Z.leb_spec m2 m1), (Z.leb_spec m1 m2); try lia; reflexivity.
  - left. assert ((e1 =? e2) = false) as Heq by now apply Z.eqb_neq.
    rewrite (Z.eqb_sym e2 e1), Heq.
    destruct (Z.ltb_spec e2 e1), (Z.ltb_spec e1 e2); try lia; reflexivity.
Qed.

Lemma sail_fsplit_S_fields (x : word32) :
  Sail.fsplit_S x =
    (bool_to_bv 1 (f32_sign x), bv_extract 23 8 x, bv_extract 0 23 x).
Proof.
  unfold Sail.fsplit_S, f32_sign. now rewrite sail_sign_31_word, sail_exp_23, sail_mant_0.
Qed.

Lemma sail_fsplit_S_injective (x y : word32) :
  f32_sign x = f32_sign y ->
  bv_extract 23 8 x = bv_extract 23 8 y ->
  bv_extract 0 23 x = bv_extract 0 23 y ->
  x = y.
Proof.
  intros Hsign Hexp Hfrac.
  assert (Hx : bv_concat 32 (bool_to_bv 1 (f32_sign x))
      (bv_concat 31 (bv_extract 23 8 x) (bv_extract 0 23 x)) = x).
  { unfold f32_sign. rewrite <- sail_sign_31_word.
    change (bv_concat 32 (bv_extract 31 1 x)
      (bv_concat 31 (bv_extract 23 8 x) (bv_extract 0 23 x)) = x).
    rewrite <- (extract_join 8 23 0), <- (extract_join 1 31 0).
    apply extract_all. }
  assert (Hy : bv_concat 32 (bool_to_bv 1 (f32_sign y))
      (bv_concat 31 (bv_extract 23 8 y) (bv_extract 0 23 y)) = y).
  { unfold f32_sign. rewrite <- sail_sign_31_word.
    change (bv_concat 32 (bv_extract 31 1 y)
      (bv_concat 31 (bv_extract 23 8 y) (bv_extract 0 23 y)) = y).
    rewrite <- (extract_join 8 23 0), <- (extract_join 1 31 0).
    apply extract_all. }
  now rewrite Hsign, Hexp, Hfrac, Hy in Hx.
Qed.

Lemma sail_fle_S_zero_cases (x : word32) :
  Sail.f_is_neg_zero_S x = (f32_sign x && f32_is_zero x)%bool /\
  Sail.f_is_pos_zero_S x = (negb (f32_sign x) && f32_is_zero x)%bool.
Proof.
  unfold Sail.f_is_neg_zero_S, Sail.f_is_pos_zero_S, f32_is_zero, f32_exp, f32_frac.
  rewrite sail_fsplit_S_fields, eq_vec_zeros8, eq_vec_zeros23, bool_decide_and.
  destruct (f32_sign x); split; reflexivity.
Qed.

Theorem sail_fle_S_opposite_or_equal (x y : word32) :
  (f32_is_zero x && f32_is_zero y)%bool = false ->
  fst (Sail.fle_S x y true) = negb (fst (Sail.fle_S y x true)) \/ x = y.
Proof.
  intro Hzero.
  unfold Sail.fle_S. rewrite !sail_fsplit_S_fields.
  destruct (sail_fle_S_zero_cases x) as [Hxn Hxp].
  destruct (sail_fle_S_zero_cases y) as [Hyn Hyp].
  rewrite Hxn, Hxp, Hyn, Hyp.
  remember (f32_sign x) as sx eqn:Hsx.
  remember (f32_sign y) as sy eqn:Hsy.
  destruct sx, sy; cbn beta iota zeta;
    cbn [andb orb negb fst];
    try solve [left; now rewrite Hzero].
  all: repeat
    lazymatch goal with
    | |- context [@eq_vec 8 ?a ?b] =>
        let Heq := fresh "Hexponent" in
        assert (Heq : @eq_vec 8 a b = Z.eqb (bv_unsigned a) (bv_unsigned b))
          by (destruct (Z.eqb_spec (bv_unsigned a) (bv_unsigned b)) as [E | E];
            [apply eq_vec_true_iff, bv_eq; exact E |
             apply eq_vec_false_iff; intro H; apply E; now rewrite H]);
        rewrite Heq; clear Heq
    end.
  all: repeat match goal with
    | |- context [@eq_vec 1 (bool_to_bv 1 ?b) ?lit] =>
        let value := eval vm_compute in (@eq_vec 1 (bool_to_bv 1 b) lit) in
        change (@eq_vec 1 (bool_to_bv 1 b) lit) with value
    end.
  all: cbn [andb orb negb fst].
  all: rewrite ?orb_false_r.
  all: try solve [left; now rewrite Hzero | left; now rewrite andb_comm, Hzero].
  all: rewrite ?sail_uint_unsigned.
  all: first
    [ solve [destruct (lexicographic_complement
        (bv_unsigned (bv_extract 23 8 x)) (bv_unsigned (bv_extract 23 8 y))
        (bv_unsigned (bv_extract 0 23 x)) (bv_unsigned (bv_extract 0 23 y))) as [Horder|[He Hm]];
        [left; exact Horder |
          right; apply sail_fsplit_S_injective; [congruence|now apply bv_eq|now apply bv_eq]]]
    | solve [destruct (reverse_lexicographic_complement
        (bv_unsigned (bv_extract 23 8 x)) (bv_unsigned (bv_extract 23 8 y))
        (bv_unsigned (bv_extract 0 23 x)) (bv_unsigned (bv_extract 0 23 y))) as [Horder|[He Hm]];
        [left; exact Horder |
          right; apply sail_fsplit_S_injective; [congruence|now apply bv_eq|now apply bv_eq]]] ].
Qed.

Lemma sail_fsplit_D_fields (x : word64) :
  Sail.fsplit_D x =
    (bool_to_bv 1 (f64_sign x), bv_extract 52 11 x, bv_extract 0 52 x).
Proof.
  unfold Sail.fsplit_D, f64_sign. now rewrite sail_sign_63_word, sail_exp_52, sail_mant_51_0.
Qed.

Lemma sail_fsplit_D_injective (x y : word64) :
  f64_sign x = f64_sign y ->
  bv_extract 52 11 x = bv_extract 52 11 y ->
  bv_extract 0 52 x = bv_extract 0 52 y ->
  x = y.
Proof.
  intros Hsign Hexp Hfrac.
  assert (Hx : bv_concat 64 (bool_to_bv 1 (f64_sign x))
      (bv_concat 63 (bv_extract 52 11 x) (bv_extract 0 52 x)) = x).
  { unfold f64_sign. rewrite <- sail_sign_63_word.
    change (bv_concat 64 (bv_extract 63 1 x)
      (bv_concat 63 (bv_extract 52 11 x) (bv_extract 0 52 x)) = x).
    rewrite <- (extract_join 11 52 0), <- (extract_join 1 63 0).
    apply extract_all. }
  assert (Hy : bv_concat 64 (bool_to_bv 1 (f64_sign y))
      (bv_concat 63 (bv_extract 52 11 y) (bv_extract 0 52 y)) = y).
  { unfold f64_sign. rewrite <- sail_sign_63_word.
    change (bv_concat 64 (bv_extract 63 1 y)
      (bv_concat 63 (bv_extract 52 11 y) (bv_extract 0 52 y)) = y).
    rewrite <- (extract_join 11 52 0), <- (extract_join 1 63 0).
    apply extract_all. }
  now rewrite Hsign, Hexp, Hfrac, Hy in Hx.
Qed.

Lemma sail_fle_D_zero_cases (x : word64) :
  Sail.f_is_neg_zero_D x = (f64_sign x && f64_is_zero x)%bool /\
  Sail.f_is_pos_zero_D x = (negb (f64_sign x) && f64_is_zero x)%bool.
Proof.
  unfold Sail.f_is_neg_zero_D, Sail.f_is_pos_zero_D, f64_is_zero, f64_exp, f64_frac.
  rewrite sail_fsplit_D_fields, eq_vec_zeros11, eq_vec_zeros52, bool_decide_and.
  destruct (f64_sign x); split; reflexivity.
Qed.

Theorem sail_fle_D_opposite_or_equal (x y : word64) :
  (f64_is_zero x && f64_is_zero y)%bool = false ->
  fst (Sail.fle_D x y true) = negb (fst (Sail.fle_D y x true)) \/ x = y.
Proof.
  intro Hzero.
  unfold Sail.fle_D. rewrite !sail_fsplit_D_fields.
  destruct (sail_fle_D_zero_cases x) as [Hxn Hxp].
  destruct (sail_fle_D_zero_cases y) as [Hyn Hyp].
  rewrite Hxn, Hxp, Hyn, Hyp.
  remember (f64_sign x) as sx eqn:Hsx.
  remember (f64_sign y) as sy eqn:Hsy.
  destruct sx, sy; cbn beta iota zeta;
    cbn [andb orb negb fst];
    try solve [left; now rewrite Hzero].
  all: repeat
    lazymatch goal with
    | |- context [@eq_vec 11 ?a ?b] =>
        let Heq := fresh "Hexponent" in
        assert (Heq : @eq_vec 11 a b = Z.eqb (bv_unsigned a) (bv_unsigned b))
          by (destruct (Z.eqb_spec (bv_unsigned a) (bv_unsigned b)) as [E | E];
            [apply eq_vec_true_iff, bv_eq; exact E |
             apply eq_vec_false_iff; intro H; apply E; now rewrite H]);
        rewrite Heq; clear Heq
    end.
  all: repeat match goal with
    | |- context [@eq_vec 1 (bool_to_bv 1 ?b) ?lit] =>
        let value := eval vm_compute in (@eq_vec 1 (bool_to_bv 1 b) lit) in
        change (@eq_vec 1 (bool_to_bv 1 b) lit) with value
    end.
  all: cbn [andb orb negb fst].
  all: rewrite ?orb_false_r.
  all: try solve [left; now rewrite Hzero | left; now rewrite andb_comm, Hzero].
  all: rewrite ?sail_uint_unsigned.
  all: first
    [ solve [destruct (lexicographic_complement
        (bv_unsigned (bv_extract 52 11 x)) (bv_unsigned (bv_extract 52 11 y))
        (bv_unsigned (bv_extract 0 52 x)) (bv_unsigned (bv_extract 0 52 y))) as [Horder|[He Hm]];
        [left; exact Horder |
          right; apply sail_fsplit_D_injective; [congruence|now apply bv_eq|now apply bv_eq]]]
    | solve [destruct (reverse_lexicographic_complement
        (bv_unsigned (bv_extract 52 11 x)) (bv_unsigned (bv_extract 52 11 y))
        (bv_unsigned (bv_extract 0 52 x)) (bv_unsigned (bv_extract 0 52 y))) as [Horder|[He Hm]];
        [left; exact Horder |
          right; apply sail_fsplit_D_injective; [congruence|now apply bv_eq|now apply bv_eq]]] ].
Qed.
