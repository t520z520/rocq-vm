From Stdlib Require Import ZArith Lia.
From stdpp Require Import numbers bitvector.definitions.

Open Scope Z_scope.

Lemma lor_shift_add m (hi : Z) (lo : bv m) :
  Z.lor (Z.shiftl hi (Z.of_N m)) (bv_unsigned lo) =
    hi * 2 ^ Z.of_N m + bv_unsigned lo.
Proof.
  assert (Hdisjoint : Z.land (Z.shiftl hi (Z.of_N m)) (bv_unsigned lo) = 0).
  { apply Z.bits_inj. intro k. rewrite Z.land_spec, Z.testbit_0_l.
    destruct (Z_lt_ge_dec k 0) as [Hneg|Hnonneg].
    - now rewrite (Z.testbit_neg_r _ _ Hneg).
    - rewrite Z.shiftl_spec by lia.
      destruct (Z_lt_ge_dec k (Z.of_N m)) as [Hlow|Hhigh].
      + rewrite Z.testbit_neg_r by lia. reflexivity.
      + assert (Z.testbit (bv_unsigned lo) k = false) as Hz.
        { destruct (bv_unsigned_in_range m lo) as [Hlo Hbnd].
          apply (proj1 (Z.bounded_iff_bits_nonneg (Z.of_N m) (bv_unsigned lo)
            (N2Z.is_nonneg m) Hlo)); [exact Hbnd | lia]. }
        now rewrite Hz, Bool.andb_false_r. }
  pose proof (Z.add_lor_land (Z.shiftl hi (Z.of_N m)) (bv_unsigned lo)) as H.
  rewrite Hdisjoint, Z.add_0_r in H.
  rewrite H, Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.

Lemma concat_unsigned_add n m (hi : bv n) (lo : bv m) :
  bv_unsigned (bv_concat (n + m) hi lo) =
    bv_unsigned hi * 2 ^ Z.of_N m + bv_unsigned lo.
Proof.
  rewrite bv_concat_unsigned by reflexivity. apply lor_shift_add.
Qed.

Lemma extract_concat_high n m w (hi : bv n) (lo : bv m) :
  bv_extract m w (bv_concat (n + m) hi lo) = bv_extract 0 w hi.
Proof.
  apply bv_eq. rewrite bv_extract_unsigned, concat_unsigned_add, bv_extract_0_unsigned.
  rewrite Z.shiftr_div_pow2 by lia.
  rewrite Z.div_add_l by (apply Z.pow_nonzero; lia).
  rewrite Z.div_small by apply bv_unsigned_in_range. now rewrite Z.add_0_r.
Qed.

Lemma extract_concat_low n m s w (hi : bv n) (lo : bv m) :
  (s + w <= m)%N ->
  bv_extract s w (bv_concat (n + m) hi lo) = bv_extract s w lo.
Proof.
  intro Hbits. apply bv_eq. rewrite !bv_extract_unsigned, concat_unsigned_add.
  rewrite !Z.shiftr_div_pow2 by lia.
  assert (Hs : (Z.of_N s + Z.of_N w <= Z.of_N m)%Z).
  { rewrite <- N2Z.inj_add. lia. }
  assert (Hp : (Z.of_N m = Z.of_N s + (Z.of_N w + (Z.of_N m - Z.of_N s - Z.of_N w)))%Z) by lia.
  rewrite Hp at 1.
  rewrite !Z.pow_add_r by lia.
  replace (bv_unsigned hi *
       (2 ^ Z.of_N s * (2 ^ Z.of_N w * 2 ^ (Z.of_N m - Z.of_N s - Z.of_N w))) +
       bv_unsigned lo)
    with (bv_unsigned lo +
      (bv_unsigned hi * 2 ^ (Z.of_N m - Z.of_N s - Z.of_N w) * 2 ^ Z.of_N w) *
      2 ^ Z.of_N s) by ring.
  rewrite Z.div_add by (apply Z.pow_nonzero; lia).
  unfold bv_wrap, bv_modulus. now rewrite Z.mod_add by (apply Z.pow_nonzero; lia).
Qed.

Lemma extract_all n (x : bv n) : bv_extract 0 n x = x.
Proof.
  apply bv_eq. rewrite bv_extract_0_unsigned. apply bv_wrap_small, bv_unsigned_in_range.
Qed.
