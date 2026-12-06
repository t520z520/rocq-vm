(** * Bit-exact ordered floating-point comparison for FMIN/FMAX *)
From Stdlib Require Import ZArith Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge
  XRegBridge ScalarAccessFpMinMaxOrder.

Open Scope Z_scope.

Theorem sail_fle_S_ordered_bits (x y : word32) :
  (f32_is_zero x && f32_is_zero y)%bool = false ->
  fst (Sail.fle_S x y true) = fp_minmax_ordered_le
    (f32_sign x) (f32_sign y) (f32_exp x) (f32_exp y) (f32_frac x) (f32_frac y).
Proof.
  intro Hzero. unfold fp_minmax_ordered_le, f32_exp, f32_frac.
  unfold Sail.fle_S. rewrite !sail_fsplit_S_fields.
  destruct (sail_fle_S_zero_cases x) as [Hxn Hxp].
  destruct (sail_fle_S_zero_cases y) as [Hyn Hyp].
  rewrite Hxn, Hxp, Hyn, Hyp.
  remember (f32_sign x) as sx eqn:Hsx.
  remember (f32_sign y) as sy eqn:Hsy.
  destruct sx, sy; cbn beta iota zeta;
    cbn [andb orb negb fst].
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
  all: try rewrite Hzero.
  all: rewrite ?sail_uint_unsigned.
  all: reflexivity.
Qed.

Theorem sail_fle_D_ordered_bits (x y : word64) :
  (f64_is_zero x && f64_is_zero y)%bool = false ->
  fst (Sail.fle_D x y true) = fp_minmax_ordered_le
    (f64_sign x) (f64_sign y) (f64_exp x) (f64_exp y) (f64_frac x) (f64_frac y).
Proof.
  intro Hzero. unfold fp_minmax_ordered_le, f64_exp, f64_frac.
  unfold Sail.fle_D. rewrite !sail_fsplit_D_fields.
  destruct (sail_fle_D_zero_cases x) as [Hxn Hxp].
  destruct (sail_fle_D_zero_cases y) as [Hyn Hyp].
  rewrite Hxn, Hxp, Hyn, Hyp.
  remember (f64_sign x) as sx eqn:Hsx.
  remember (f64_sign y) as sy eqn:Hsy.
  destruct sx, sy; cbn beta iota zeta;
    cbn [andb orb negb fst].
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
  all: try rewrite Hzero.
  all: rewrite ?sail_uint_unsigned.
  all: reflexivity.
Qed.
