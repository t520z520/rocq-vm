From Stdlib Require Import ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge XRegBridge CauseLegalizationFixture.

Open Scope Z_scope.

Local Definition encoded_cause (irq : bool) (n : nat) : word64 :=
  Z_to_bv 64 (Z.of_nat n + if irq then 2 ^ 63 else 0).

Local Lemma cause_high_is_quotient (v : word64) :
  bv_unsigned (bv_extract 6 57 v) = bv_unsigned (bv_extract 0 63 v) / 64.
Proof.
  rewrite bv_extract_unsigned, bv_extract_0_unsigned, Z.shiftr_div_pow2 by lia.
  unfold bv_wrap, bv_modulus.
  change ((bv_unsigned v / 64) mod (2 ^ 57) = bv_unsigned v mod (2 ^ 63) / 64).
  set (q := bv_unsigned v / (2 ^ 63)).
  set (r := bv_unsigned v mod (2 ^ 63)).
  pose proof (Z.div_mod (bv_unsigned v) (2 ^ 63) ltac:(discriminate)) as Hsplit.
  fold q r in Hsplit. rewrite Hsplit at 1.
  replace (2 ^ 63 * q + r) with ((q * 2 ^ 57) * 64 + r) by (replace (2 ^ 63) with (2 ^ 57 * 64) by reflexivity; ring).
  rewrite Z.div_add_l by lia.
  rewrite Z.add_comm, Z.mod_add by discriminate.
  apply Z.mod_small.
  pose proof (Z.mod_pos_bound (bv_unsigned v) (2 ^ 63) ltac:(lia)) as Hr.
  fold r in Hr. split.
  - apply Z.div_pos; lia.
  - apply Z.div_lt_upper_bound; lia.
Qed.

Local Lemma cause_mask_rejects (code mask : bv 63) shift :
  0 <= 63 - shift ->
  0 < Z.shiftr (bv_unsigned code) shift < 2 ^ (63 - shift) ->
  Z.shiftr (bv_unsigned mask) shift = Z.ones (63 - shift) ->
  @neq_vec 63 (@and_vec 63 code mask) (Z_to_bv 63 0) = true.
Proof.
  intros Hshift Hrange Hmask.
  unfold neq_vec. apply Bool.negb_true_iff, Bool.not_true_is_false.
  intro Hsame. apply eq_vec_true_iff in Hsame.
  change (bv_and code mask = Z_to_bv 63 0) in Hsame.
  pose proof (f_equal (fun v => Z.shiftr (bv_unsigned v) shift) Hsame) as Hz.
  cbn beta in Hz. rewrite bv_and_unsigned, Z.shiftr_land, Hmask, Z.land_ones in Hz by exact Hshift.
  rewrite Z.mod_small in Hz by lia.
  change (Z.shiftr (bv_unsigned code) shift = Z.shiftr 0 shift) in Hz.
  rewrite Z.shiftr_0_l in Hz. lia.
Qed.

Local Lemma cause_high_mask_rejects (code : bv 63) :
  64 <= bv_unsigned code ->
  @neq_vec 63 (@and_vec 63 code (@Sail.sign_extend' 8 63 (Z_to_bv 8 192)))
    (Z_to_bv 63 0) = true /\
  @neq_vec 63 (@and_vec 63 code (@Sail.sign_extend' 8 63 (Z_to_bv 8 240)))
    (Z_to_bv 63 0) = true.
Proof.
  intro Hhigh. pose proof (bv_unsigned_in_range 63 code) as Hr.
  split.
  - apply (cause_mask_rejects _ _ 6); [lia | | reflexivity].
    rewrite Z.shiftr_div_pow2 by lia. split.
    + assert (1 <= bv_unsigned code / 64) by (apply Z.div_le_lower_bound; lia). lia.
    + apply Z.div_lt_upper_bound; [lia | change (bv_unsigned code < 2 ^ 63); exact (proj2 Hr)].
  - apply (cause_mask_rejects _ _ 4); [lia | | reflexivity].
    rewrite Z.shiftr_div_pow2 by lia. split.
    + assert (1 <= bv_unsigned code / 16) by (apply Z.div_le_lower_bound; lia). lia.
    + apply Z.div_lt_upper_bound; [lia | change (bv_unsigned code < 2 ^ 63); exact (proj2 Hr)].
Qed.

Local Lemma cause_high_rejected_both (old v : word64) supervisor :
  bv_unsigned (bv_extract 6 57 v) <> 0 ->
  Sail.legalize_cause old v supervisor = ST.returnM (legalize_cause_rva20s64 old v supervisor).
Proof.
  intro Hhigh.
  assert (Hcause : 64 <= bv_unsigned (bv_extract 0 63 v)).
  { rewrite cause_high_is_quotient in Hhigh.
    pose proof (bv_unsigned_in_range 63 (bv_extract 0 63 v)) as Hr.
    destruct (Z_lt_ge_dec (bv_unsigned (bv_extract 0 63 v)) 64) as [Hlt | Hge].
    - exfalso. apply Hhigh, Z.div_small. split; [exact (proj1 Hr) | exact Hlt].
    - lia. }
  assert (Hleb : (bv_unsigned (bv_extract 0 63 v) <=? 31) = false)
    by (apply Z.leb_gt; lia).
  assert (Hhigh_eq : (bv_unsigned (bv_extract 6 57 v) =? 0) = false)
    by now apply Z.eqb_neq.
  destruct (cause_high_mask_rejects (bv_extract 0 63 v) Hcause) as [Hexc Hint].
  unfold legalize_cause_rva20s64. cbn zeta. rewrite Hleb, Hhigh_eq.
  unfold Sail.legalize_cause, Sail.Mk_Mcause.
  assert (Hcode : Sail._get_Mcause_Cause v = bv_extract 0 63 v) by reflexivity.
  assert (Hleb_sail : (uint (Sail._get_Mcause_Cause v) <=? 31) = false).
  { rewrite sail_uint_unsigned. exact Hleb. }
  cbn beta zeta. rewrite Hleb_sail.
  rewrite !Bool.andb_false_r. cbn beta iota zeta.
  lazymatch goal with
  | |- context [if ?is_irq then _ else _] => destruct is_irq
  end; cbn beta iota zeta.
  all: lazymatch goal with
  | |- context [if ?masked then _ else _] =>
      assert (Hmask : masked = true);
        [ lazymatch masked with
          | @neq_vec _ (@and_vec _ ?code ?mask) ?zero =>
              assert (Hzero : zero = Z_to_bv 63 0) by (apply bv_eq; vm_compute; reflexivity);
              rewrite Hcode, Hzero;
              first
                [ assert (Hsame : mask = @Sail.sign_extend' 8 63 (Z_to_bv 8 240))
                    by (apply bv_eq; vm_compute; reflexivity);
                  rewrite Hsame; exact Hint
                | assert (Hsame : mask = @Sail.sign_extend' 8 63 (Z_to_bv 8 192))
                    by (apply bv_eq; vm_compute; reflexivity);
                  rewrite Hsame; exact Hexc ]
          end
        | rewrite Hmask; reflexivity ]
  end.
Qed.

Local Lemma cause_high_zero_encodes (v : word64) :
  bv_unsigned (bv_extract 6 57 v) = 0 ->
  exists irq (n : nat), (n < 64)%nat /\ v = encoded_cause irq n.
Proof.
  intro Hhigh. rewrite cause_high_is_quotient in Hhigh.
  set (low := bv_unsigned (bv_extract 0 63 v)).
  assert (Hlow_range : 0 <= low < 64).
  { pose proof (bv_unsigned_in_range 63 (bv_extract 0 63 v)) as Hr. fold low in Hr.
    split; [lia |].
    destruct (Z_lt_ge_dec low 64); [assumption |].
    assert (1 <= low / 64) by (apply Z.div_le_lower_bound; lia). lia. }
  set (irq := bv_unsigned v / (2 ^ 63)).
  assert (Hirq : 0 <= irq < 2).
  { unfold irq. pose proof (bv_unsigned_in_range 64 v) as Hv. split.
    - apply Z.div_pos; lia.
    - apply Z.div_lt_upper_bound; [lia | change (bv_unsigned v < bv_modulus 64); exact (proj2 Hv)]. }
  assert (Hsplit : bv_unsigned v = (2 ^ 63) * irq + low).
  { unfold irq, low. rewrite bv_extract_0_unsigned.
    unfold bv_wrap, bv_modulus.
    change (bv_unsigned v = (2 ^ 63) * (bv_unsigned v / (2 ^ 63)) +
      bv_unsigned v mod (2 ^ 63)).
    apply Z.div_mod. discriminate. }
  assert (Hnat : (Z.to_nat low < 64)%nat) by lia.
  destruct (Z.eq_dec irq 0) as [Hzero | Hnonzero].
  - exists false, (Z.to_nat low). split; [exact Hnat |].
    unfold encoded_cause. apply bv_eq. rewrite Z2Nat.id by lia.
    rewrite Z_to_bv_small by (unfold bv_modulus; cbn [Z.of_N]; lia).
    lia.
  - assert (Hone : irq = 1) by lia.
    exists true, (Z.to_nat low). split; [exact Hnat |].
    unfold encoded_cause. apply bv_eq. rewrite Z2Nat.id by lia.
    rewrite Z_to_bv_small by (unfold bv_modulus; cbn [Z.of_N]; lia).
    lia.
Qed.

Theorem legalize_cause_rva20s64_agrees (old v : word64) supervisor :
  Sail.legalize_cause old v supervisor =
  ST.returnM (legalize_cause_rva20s64 old v supervisor).
Proof.
  destruct (Z.eq_dec (bv_unsigned (bv_extract 6 57 v)) 0) as [Hzero | Hhigh].
  - destruct (cause_high_zero_encodes v Hzero) as (irq & n & Hn & ->).
    now apply low_cause_legalizers_agree.
  - now apply cause_high_rejected_both.
Qed.
