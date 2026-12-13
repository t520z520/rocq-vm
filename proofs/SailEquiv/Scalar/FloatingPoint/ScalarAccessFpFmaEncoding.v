(** * R4 encodings and source decoding for the fused multiply-add family *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge Bitfield.

Open Scope Z_scope.

Definition fp_fma_opcode (op : FpFmaOp) : bv 7 :=
  Z_to_bv 7 (match op with FmaMADD => 0x43 | FmaMSUB => 0x47
    | FmaNMSUB => 0x4B | FmaNMADD => 0x4F end).

Definition fp_fma_fmt (fmt : FpWidth) : bv 2 :=
  Z_to_bv 2 (match fmt with Fp32 => 0 | Fp64 => 1 end).

Definition encode_fp_fma fmt op rm (rd rs1 rs2 rs3 : freg_id) : word32 :=
  bv_concat 32 rs3 (bv_concat 27 (fp_fma_fmt fmt) (bv_concat 25 rs2
    (bv_concat 20 rs1 (bv_concat 15 (Sail.encdec_rounding_mode_forwards rm)
      (bv_concat 12 rd (fp_fma_opcode op)))))).

Local Ltac fp_fma_low n m := rewrite (extract_concat_low n m) by lia.
Local Ltac fp_fma_high n m := rewrite (extract_concat_high n m); apply extract_all.

Lemma encode_fp_fma_opcode fmt op rm rd rs1 rs2 rs3 :
  bv_extract 0 7 (encode_fp_fma fmt op rm rd rs1 rs2 rs3) = fp_fma_opcode op.
Proof.
  unfold encode_fp_fma. fp_fma_low 5%N 27%N. fp_fma_low 2%N 25%N.
  fp_fma_low 5%N 20%N. fp_fma_low 5%N 15%N. fp_fma_low 3%N 12%N.
  fp_fma_low 5%N 7%N. apply extract_all.
Qed.

Lemma encode_fp_fma_fmt fmt op rm rd rs1 rs2 rs3 :
  bv_extract 25 2 (encode_fp_fma fmt op rm rd rs1 rs2 rs3) = fp_fma_fmt fmt.
Proof. unfold encode_fp_fma. fp_fma_low 5%N 27%N. fp_fma_high 2%N 25%N. Qed.

Lemma encode_fp_fma_funct3 fmt op rm rd rs1 rs2 rs3 :
  bv_extract 12 3 (encode_fp_fma fmt op rm rd rs1 rs2 rs3) = Sail.encdec_rounding_mode_forwards rm.
Proof.
  unfold encode_fp_fma. fp_fma_low 5%N 27%N. fp_fma_low 2%N 25%N.
  fp_fma_low 5%N 20%N. fp_fma_low 5%N 15%N. fp_fma_high 3%N 12%N.
Qed.

Lemma encode_fp_fma_rs3 fmt op rm rd rs1 rs2 rs3 :
  bv_extract 27 5 (encode_fp_fma fmt op rm rd rs1 rs2 rs3) = rs3.
Proof. unfold encode_fp_fma. fp_fma_high 5%N 27%N. Qed.

Lemma encode_fp_fma_rs2 fmt op rm rd rs1 rs2 rs3 :
  bv_extract 20 5 (encode_fp_fma fmt op rm rd rs1 rs2 rs3) = rs2.
Proof.
  unfold encode_fp_fma. fp_fma_low 5%N 27%N. fp_fma_low 2%N 25%N. fp_fma_high 5%N 20%N.
Qed.

Lemma encode_fp_fma_rs1 fmt op rm rd rs1 rs2 rs3 :
  bv_extract 15 5 (encode_fp_fma fmt op rm rd rs1 rs2 rs3) = rs1.
Proof.
  unfold encode_fp_fma. fp_fma_low 5%N 27%N. fp_fma_low 2%N 25%N.
  fp_fma_low 5%N 20%N. fp_fma_high 5%N 15%N.
Qed.

Lemma encode_fp_fma_rd fmt op rm rd rs1 rs2 rs3 :
  bv_extract 7 5 (encode_fp_fma fmt op rm rd rs1 rs2 rs3) = rd.
Proof.
  unfold encode_fp_fma. fp_fma_low 5%N 27%N. fp_fma_low 2%N 25%N.
  fp_fma_low 5%N 20%N. fp_fma_low 5%N 15%N. fp_fma_low 3%N 12%N. fp_fma_high 5%N 7%N.
Qed.

Lemma vm_decode_fp_fma fmt op rm rd rs1 rs2 rs3 :
  decode32 (encode_fp_fma fmt op rm rd rs1 rs2 rs3) =
  Some (I_FFma fmt op (Sail.encdec_rounding_mode_forwards rm) rd rs1 rs2 rs3).
Proof.
  unfold decode32. cbn beta zeta. rewrite encode_fp_fma_opcode.
  destruct op; cbn [fp_fma_opcode].
  1: change (bv_unsigned (Z_to_bv 7 0x43)) with 0x43.
  2: change (bv_unsigned (Z_to_bv 7 0x47)) with 0x47.
  3: change (bv_unsigned (Z_to_bv 7 0x4B)) with 0x4B.
  4: change (bv_unsigned (Z_to_bv 7 0x4F)) with 0x4F.
  all: cbn beta iota zeta; rewrite encode_fp_fma_fmt, encode_fp_fma_funct3,
    encode_fp_fma_rd, encode_fp_fma_rs1, encode_fp_fma_rs2, encode_fp_fma_rs3;
    destruct fmt; reflexivity.
Qed.
