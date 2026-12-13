(** * Symbolic encodings of FEQ, FLT, and FLE in both FP widths *)
From Stdlib Require Import Bool List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Decode Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude
  Bitfield MemComposition.

Open Scope Z_scope.

Definition fp_compare_funct7 (fmt : FpWidth) : bv 7 :=
  Z_to_bv 7 (match fmt with Fp32 => 0x50 | Fp64 => 0x51 end).
Definition fp_compare_funct3 (op : FpCmpOp) : bv 3 :=
  Z_to_bv 3 (match op with FpLE => 0 | FpLT => 1 | FpEQ => 2 end).
Definition encode_fp_compare fmt op (rd : reg_id) (rs1 rs2 : freg_id) : word32 :=
  bv_concat 32 (fp_compare_funct7 fmt)
    (bv_concat 25 rs2 (bv_concat 20 rs1 (bv_concat 15 (fp_compare_funct3 op)
      (bv_concat 12 rd (Z_to_bv 7 0x53))))).

Local Ltac fp_compare_low n m := rewrite (extract_concat_low n m) by lia.
Local Ltac fp_compare_high n m := rewrite (extract_concat_high n m); apply extract_all.

Lemma encode_fp_compare_opcode fmt op rd rs1 rs2 :
  bv_extract 0 7 (encode_fp_compare fmt op rd rs1 rs2) = Z_to_bv 7 0x53.
Proof.
  unfold encode_fp_compare. fp_compare_low 7%N 25%N. fp_compare_low 5%N 20%N.
  fp_compare_low 5%N 15%N. fp_compare_low 3%N 12%N. fp_compare_low 5%N 7%N. apply extract_all.
Qed.

Lemma encode_fp_compare_funct7 fmt op rd rs1 rs2 :
  bv_extract 25 7 (encode_fp_compare fmt op rd rs1 rs2) = fp_compare_funct7 fmt.
Proof. unfold encode_fp_compare. fp_compare_high 7%N 25%N. Qed.

Lemma encode_fp_compare_funct3 fmt op rd rs1 rs2 :
  bv_extract 12 3 (encode_fp_compare fmt op rd rs1 rs2) = fp_compare_funct3 op.
Proof.
  unfold encode_fp_compare. fp_compare_low 7%N 25%N.
  fp_compare_low 5%N 20%N. fp_compare_low 5%N 15%N. fp_compare_high 3%N 12%N.
Qed.

Lemma encode_fp_compare_rs1 fmt op rd rs1 rs2 :
  bv_extract 15 5 (encode_fp_compare fmt op rd rs1 rs2) = rs1.
Proof.
  unfold encode_fp_compare. fp_compare_low 7%N 25%N. fp_compare_low 5%N 20%N. fp_compare_high 5%N 15%N.
Qed.

Lemma encode_fp_compare_rs2 fmt op rd rs1 rs2 :
  bv_extract 20 5 (encode_fp_compare fmt op rd rs1 rs2) = rs2.
Proof. unfold encode_fp_compare. fp_compare_low 7%N 25%N. fp_compare_high 5%N 20%N. Qed.

Lemma encode_fp_compare_rd fmt op rd rs1 rs2 :
  bv_extract 7 5 (encode_fp_compare fmt op rd rs1 rs2) = rd.
Proof.
  unfold encode_fp_compare. fp_compare_low 7%N 25%N.
  fp_compare_low 5%N 20%N. fp_compare_low 5%N 15%N. fp_compare_low 3%N 12%N. fp_compare_high 5%N 7%N.
Qed.

Local Lemma encode_fp_compare_funct5 fmt op rd rs1 rs2 :
  bv_extract 27 5 (encode_fp_compare fmt op rd rs1 rs2) = Z_to_bv 5 0x14.
Proof.
  pose proof (MemComposition.bv_extract_extract 2 5 25 7 32
    (encode_fp_compare fmt op rd rs1 rs2) ltac:(lia)) as H.
  change (bv_extract 2 5 (bv_extract 25 7 (encode_fp_compare fmt op rd rs1 rs2)) =
    bv_extract 27 5 (encode_fp_compare fmt op rd rs1 rs2)) in H.
  rewrite <- H, encode_fp_compare_funct7.
  destruct fmt; reflexivity.
Qed.

Local Lemma encode_fp_compare_fmt fmt op rd rs1 rs2 :
  bv_extract 25 2 (encode_fp_compare fmt op rd rs1 rs2) =
  Z_to_bv 2 (match fmt with Fp32 => 0 | Fp64 => 1 end).
Proof.
  pose proof (MemComposition.bv_extract_extract 0 2 25 7 32
    (encode_fp_compare fmt op rd rs1 rs2) ltac:(lia)) as H.
  change (bv_extract 0 2 (bv_extract 25 7 (encode_fp_compare fmt op rd rs1 rs2)) =
    bv_extract 25 2 (encode_fp_compare fmt op rd rs1 rs2)) in H.
  rewrite <- H, encode_fp_compare_funct7. destruct fmt; apply bv_eq; vm_compute; reflexivity.
Qed.

Lemma vm_decode_fp_compare fmt op rd rs1 rs2 :
  decode32 (encode_fp_compare fmt op rd rs1 rs2) = Some (I_FCmp fmt op rd rs1 rs2).
Proof.
  unfold decode32. cbn beta zeta. rewrite encode_fp_compare_opcode.
  change (bv_unsigned (Z_to_bv 7 0x53)) with 0x53.
  cbn beta iota zeta.
  rewrite encode_fp_compare_fmt, encode_fp_compare_funct5, encode_fp_compare_funct3,
    encode_fp_compare_rd, encode_fp_compare_rs1, encode_fp_compare_rs2.
  destruct fmt, op; reflexivity.
Qed.
