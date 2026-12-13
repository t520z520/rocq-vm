(** * A SIG platform word admitted by the source contains only the five supported bits *)
From Stdlib Require Import ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import SailInterruptGenerator.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaSigPlatformStoreMasks.

Open Scope Z_scope.

Local Definition sig_flag (selected : bool) (bit : Z) :=
  if selected then 2 ^ bit else 0.

Local Lemma sig_flag_testbit selected bit i :
  0 <= bit ->
  Z.testbit (sig_flag selected bit) i = (selected && (i =? bit))%bool.
Proof.
  intro Hbit. destruct selected.
  - unfold sig_flag. rewrite Z.pow2_bits_eqb by assumption. apply Z.eqb_sym.
  - apply Z.testbit_0_l.
Qed.

Local Lemma sig_platform_mask_word_unsigned level meip seip msip ssip :
  bv_unsigned (scalar_sig_platform_mask_word level meip seip msip ssip) =
  Z.lor (sig_flag level 31) (Z.lor (sig_flag meip 11)
    (Z.lor (sig_flag seip 9) (Z.lor (sig_flag msip 3) (sig_flag ssip 1)))).
Proof. destruct level, meip, seip, msip, ssip; reflexivity. Qed.

Local Lemma sig_platform_low_mask_testbit i :
  Z.testbit 0xA0A i = ((i =? 11) || (i =? 9) || (i =? 3) || (i =? 1))%bool.
Proof.
  change 0xA0A with (Z.lor (sig_flag true 11) (Z.lor (sig_flag true 9)
    (Z.lor (sig_flag true 3) (sig_flag true 1)))).
  rewrite !Z.lor_spec, !sig_flag_testbit by lia.
  now rewrite !orb_assoc.
Qed.

Local Lemma sig_payload_low_31 (data : word32) i :
  0 <= i < 31 ->
  Z.testbit (bv_unsigned (bv_extract 0 31 (zext64 data))) i =
  Z.testbit (bv_unsigned data) i.
Proof.
  intro Hi. rewrite bv_extract_0_unsigned, bv_wrap_spec_low by exact Hi.
  unfold zext64. rewrite bv_zero_extend_unsigned by lia. reflexivity.
Qed.

Local Lemma sig_payload_bit_high (data : word32) i :
  32 <= i ->
  Z.testbit (bv_unsigned data) i = false.
Proof.
  intro Hi. destruct (bv_unsigned_in_range 32 data) as [Hlo Hup].
  exact ((proj1 (Z.bounded_iff_bits_nonneg 32 (bv_unsigned data)
    ltac:(lia) Hlo)) Hup i Hi).
Qed.

Theorem scalar_sig_platform_supported_word_is_mask (data : word32) st st' :
  sail_sig_platform_write st (zext64 data) = Some st' ->
  data = scalar_sig_platform_mask_word
    (bv_bit data 31) (bv_bit data 11) (bv_bit data 9) (bv_bit data 3) (bv_bit data 1).
Proof.
  unfold sail_sig_platform_write.
  destruct (Z.land (bv_unsigned (bv_extract 0 31 (zext64 data))) (Z.lnot 0xA0A) =? 0)
    eqn:Hallow; [intros _ | discriminate].
  apply Z.eqb_eq in Hallow.
  apply bv_eq, Z.bits_inj_iff'. intros i Hi.
  destruct (Z_le_gt_dec 32 i) as [Hhigh | Hlow].
  { rewrite !sig_payload_bit_high by exact Hhigh. reflexivity. }
  rewrite sig_platform_mask_word_unsigned, !Z.lor_spec, !sig_flag_testbit by lia.
  unfold bv_bit. cbn [Z.of_N].
  destruct (Z.eqb_spec i 31) as [-> | H31].
  { cbn [Z.eqb Pos.eqb]. rewrite ?andb_false_r, ?andb_true_r.
    now rewrite ?orb_false_r, ?orb_false_l. }
  destruct (Z.eqb_spec i 11) as [-> | H11].
  { cbn [Z.eqb Pos.eqb]. rewrite ?andb_false_r, ?andb_true_r.
    now rewrite ?orb_false_r, ?orb_false_l. }
  destruct (Z.eqb_spec i 9) as [-> | H9].
  { cbn [Z.eqb Pos.eqb]. rewrite ?andb_false_r, ?andb_true_r.
    now rewrite ?orb_false_r, ?orb_false_l. }
  destruct (Z.eqb_spec i 3) as [-> | H3].
  { cbn [Z.eqb Pos.eqb]. rewrite ?andb_false_r, ?andb_true_r.
    now rewrite ?orb_false_r, ?orb_false_l. }
  destruct (Z.eqb_spec i 1) as [-> | H1].
  { cbn [Z.eqb Pos.eqb]. rewrite ?andb_false_r, ?andb_true_r.
    now rewrite ?orb_false_r, ?orb_false_l. }
  assert (Hlow31 : 0 <= i < 31) by lia.
  pose proof (f_equal (fun value => Z.testbit value i) Hallow) as Hbit.
  change (Z.testbit (Z.land (bv_unsigned (bv_extract 0 31 (zext64 data))) (Z.lnot 0xA0A)) i =
    Z.testbit 0 i) in Hbit.
  rewrite Z.land_spec, Z.lnot_spec in Hbit by exact Hi.
  rewrite sig_payload_low_31, sig_platform_low_mask_testbit in Hbit by exact Hlow31.
  rewrite (proj2 (Z.eqb_neq i 11) H11), (proj2 (Z.eqb_neq i 9) H9),
    (proj2 (Z.eqb_neq i 3) H3), (proj2 (Z.eqb_neq i 1) H1) in Hbit.
  rewrite Z.testbit_0_l in Hbit.
  cbn [orb negb] in Hbit. rewrite Bool.andb_true_r in Hbit.
  rewrite ?Bool.andb_false_r. exact Hbit.
Qed.
