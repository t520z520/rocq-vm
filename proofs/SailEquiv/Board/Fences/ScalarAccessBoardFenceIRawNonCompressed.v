(** * A decoded FENCE.I word is necessarily noncompressed *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge FetchWordAgreement
  ScalarAccessBoardFenceIFieldsDecode ScalarAccessBoardFenceIEncoding
  ScalarAccessBoardFenceIDecodeComplete.

Open Scope Z_scope.

Local Lemma scalar_fencei_extract_low_two n (v : word32) :
  (2 <= n)%N -> bv_extract 0 2 (bv_extract 0 n v) = bv_extract 0 2 v.
Proof.
  intro Hwidth.
  apply bv_eq. rewrite !bv_extract_unsigned.
  unfold bv_wrap, bv_modulus. apply Z.bits_inj. intro k.
  destruct (Z_lt_ge_dec k 0); [now rewrite !Z.testbit_neg_r|].
  destruct (Z_lt_ge_dec k (Z.of_N 2));
    [|rewrite !Z.mod_pow2_bits_high by lia; reflexivity].
  rewrite !Z.mod_pow2_bits_low by lia.
  rewrite !Z.shiftr_spec by lia.
  rewrite Z.mod_pow2_bits_low by lia.
  rewrite Z.shiftr_spec by lia.
  f_equal. lia.
Qed.

Lemma scalar_fencei_raw_low_bits raw :
  decode32 raw = Some I_FenceI ->
  bv_extract 0 2 raw = Z_to_bv 2 3.
Proof.
  intro Hdecode.
  pose proof (proj1 (scalar_fencei_source_decode_iff_fields raw) Hdecode) as Hfields.
  rewrite Hfields.
  set (imm := bv_extract 20 12 raw).
  set (rs1 := bv_extract 15 5 raw).
  set (rd := bv_extract 7 5 raw).
  destruct (scalar_fencei_fields_projections imm rs1 rd) as [Hop _].
  rewrite <- (scalar_fencei_extract_low_two 7 _ ltac:(lia)), Hop.
  apply bv_eq. vm_compute. reflexivity.
Qed.

Theorem scalar_fencei_decode_is_not_rvc raw :
  decode32 raw = Some I_FenceI ->
  Sail.isRVC (@subrange_vec_dec 32 raw 15 0) = ST.returnM false.
Proof.
  intro Hdecode.
  pose proof (scalar_fencei_raw_low_bits raw Hdecode) as Hlow.
  apply sail_isRVC_base_word.
  rewrite sail_fetch_low16, scalar_fencei_extract_low_two by lia.
  exact Hlow.
Qed.
