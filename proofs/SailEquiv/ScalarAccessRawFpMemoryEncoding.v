(** * Identify floating-point loads and stores by their raw instruction fields *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.

Open Scope Z_scope.

Definition scalar_fp_mem_funct3 (fmt : FpWidth) : bv 3 :=
  Z_to_bv 3 (match fmt with Fp32 => 2 | Fp64 => 3 end).

Lemma scalar_decode_raw_fp_load raw fmt :
  bv_extract 0 7 raw = Z_to_bv 7 0x07 ->
  bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt ->
  decode32 raw = Some (I_FLoad fmt
    (bv_extract 7 5 raw) (bv_extract 15 5 raw) (imm_I raw)).
Proof.
  intros Hop Hwidth. unfold decode32. cbn beta zeta.
  rewrite Hop. cbn beta iota zeta.
  rewrite Hwidth. destruct fmt; reflexivity.
Qed.

Lemma scalar_decode_raw_fp_store raw fmt :
  bv_extract 0 7 raw = Z_to_bv 7 0x27 ->
  bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt ->
  decode32 raw = Some (I_FStore fmt
    (bv_extract 15 5 raw) (bv_extract 20 5 raw) (imm_S raw)).
Proof.
  intros Hop Hwidth. unfold decode32. cbn beta zeta.
  rewrite Hop. cbn beta iota zeta.
  rewrite Hwidth. destruct fmt; reflexivity.
Qed.

Lemma scalar_raw_fp_mem_width (raw : word32) :
  let funct3 := bv_unsigned (bv_extract 12 3 raw) in
  2 <= funct3 <= 3 ->
  exists fmt, bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt.
Proof.
  intros funct3 Hwidth.
  assert (Hcase : funct3 = 2 \/ funct3 = 3) by lia.
  destruct Hcase as [Htwo|Hthree].
  - exists Fp32. apply bv_eq. exact Htwo.
  - exists Fp64. apply bv_eq. exact Hthree.
Qed.
