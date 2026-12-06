(** * Word encodings and source decoding of FCLASS.S and FCLASS.D *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge Bitfield MemComposition.

Open Scope Z_scope.

Definition fp_class_fmt (fmt : FpWidth) : bv 2 :=
  Z_to_bv 2 (match fmt with Fp32 => 0 | Fp64 => 1 end).

Definition fp_class_funct7 (fmt : FpWidth) : bv 7 :=
  bv_concat 7 (Z_to_bv 5 0x1C) (fp_class_fmt fmt).

Definition fp_class_imm12 (fmt : FpWidth) : bv 12 :=
  bv_concat 12 (fp_class_funct7 fmt) (Z_to_bv 5 0).

Definition encode_fp_class fmt (rd : reg_id) (rs1 : freg_id) : word32 :=
  bv_concat 32 (fp_class_imm12 fmt) (bv_concat 20 rs1
    (bv_concat 15 (Z_to_bv 3 1) (bv_concat 12 rd (Z_to_bv 7 0x53)))).

Local Ltac fp_class_low n m := rewrite (extract_concat_low n m) by lia.
Local Ltac fp_class_high n m := rewrite (extract_concat_high n m); apply extract_all.

Lemma encode_fp_class_opcode fmt rd rs1 :
  bv_extract 0 7 (encode_fp_class fmt rd rs1) = Z_to_bv 7 0x53.
Proof.
  unfold encode_fp_class. fp_class_low 12%N 20%N. fp_class_low 5%N 15%N.
  fp_class_low 3%N 12%N. fp_class_low 5%N 7%N. apply extract_all.
Qed.

Lemma encode_fp_class_imm12 fmt rd rs1 :
  bv_extract 20 12 (encode_fp_class fmt rd rs1) = fp_class_imm12 fmt.
Proof. unfold encode_fp_class. fp_class_high 12%N 20%N. Qed.

Lemma encode_fp_class_funct7 fmt rd rs1 :
  bv_extract 25 7 (encode_fp_class fmt rd rs1) = fp_class_funct7 fmt.
Proof.
  pose proof (MemComposition.bv_extract_extract 5 7 20 12 32
    (encode_fp_class fmt rd rs1) ltac:(lia)) as H.
  change (bv_extract 5 7 (bv_extract 20 12 (encode_fp_class fmt rd rs1)) =
    bv_extract 25 7 (encode_fp_class fmt rd rs1)) in H.
  rewrite <- H, encode_fp_class_imm12. unfold fp_class_imm12. fp_class_high 7%N 5%N.
Qed.

Lemma encode_fp_class_funct3 fmt rd rs1 :
  bv_extract 12 3 (encode_fp_class fmt rd rs1) = Z_to_bv 3 1.
Proof.
  unfold encode_fp_class. fp_class_low 12%N 20%N.
  fp_class_low 5%N 15%N. fp_class_high 3%N 12%N.
Qed.

Lemma encode_fp_class_rs1 fmt rd rs1 :
  bv_extract 15 5 (encode_fp_class fmt rd rs1) = rs1.
Proof. unfold encode_fp_class. fp_class_low 12%N 20%N. fp_class_high 5%N 15%N. Qed.

Lemma encode_fp_class_rs2 fmt rd rs1 :
  bv_extract 20 5 (encode_fp_class fmt rd rs1) = Z_to_bv 5 0.
Proof.
  pose proof (MemComposition.bv_extract_extract 0 5 20 12 32
    (encode_fp_class fmt rd rs1) ltac:(lia)) as H.
  change (bv_extract 0 5 (bv_extract 20 12 (encode_fp_class fmt rd rs1)) =
    bv_extract 20 5 (encode_fp_class fmt rd rs1)) in H.
  rewrite <- H, encode_fp_class_imm12. unfold fp_class_imm12.
  fp_class_low 7%N 5%N. apply extract_all.
Qed.

Lemma encode_fp_class_rd fmt rd rs1 :
  bv_extract 7 5 (encode_fp_class fmt rd rs1) = rd.
Proof.
  unfold encode_fp_class. fp_class_low 12%N 20%N. fp_class_low 5%N 15%N.
  fp_class_low 3%N 12%N. fp_class_high 5%N 7%N.
Qed.

Lemma encode_fp_class_funct5 fmt rd rs1 :
  bv_extract 27 5 (encode_fp_class fmt rd rs1) = (Z_to_bv 5 0x1C).
Proof.
  pose proof (MemComposition.bv_extract_extract 2 5 25 7 32
    (encode_fp_class fmt rd rs1) ltac:(lia)) as H.
  change (bv_extract 2 5 (bv_extract 25 7 (encode_fp_class fmt rd rs1)) =
    bv_extract 27 5 (encode_fp_class fmt rd rs1)) in H.
  rewrite <- H, encode_fp_class_funct7.
  unfold fp_class_funct7. fp_class_high 5%N 2%N.
Qed.

Lemma encode_fp_class_fmt fmt rd rs1 :
  bv_extract 25 2 (encode_fp_class fmt rd rs1) = fp_class_fmt fmt.
Proof.
  pose proof (MemComposition.bv_extract_extract 0 2 25 7 32
    (encode_fp_class fmt rd rs1) ltac:(lia)) as H.
  change (bv_extract 0 2 (bv_extract 25 7 (encode_fp_class fmt rd rs1)) =
    bv_extract 25 2 (encode_fp_class fmt rd rs1)) in H.
  rewrite <- H, encode_fp_class_funct7.
  unfold fp_class_funct7. fp_class_low 5%N 2%N. apply extract_all.
Qed.

Lemma vm_decode_fp_class fmt rd rs1 :
  decode32 (encode_fp_class fmt rd rs1) =
  Some (I_FClass fmt rd rs1).
Proof.
  unfold decode32. cbn beta zeta. rewrite encode_fp_class_opcode.
  change (bv_unsigned (Z_to_bv 7 0x53)) with 0x53.
  cbn beta iota zeta.
  rewrite encode_fp_class_fmt, encode_fp_class_funct5, encode_fp_class_funct3,
    encode_fp_class_rd, encode_fp_class_rs1, encode_fp_class_rs2.
  destruct fmt; reflexivity.
Qed.
