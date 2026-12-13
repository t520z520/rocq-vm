(** * Symbolic FMIN/FMAX source encoding *)
From Stdlib Require Import Bool List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Decode Hart.
From RocqVMProofs.SailEquiv Require Import Bitfield MemComposition.

Open Scope Z_scope.

Definition fp_minmax_funct7 (fmt : FpWidth) : bv 7 :=
  Z_to_bv 7 (match fmt with Fp32 => 0x14 | Fp64 => 0x15 end).
Definition fp_minmax_funct3 (op : FpMinMaxOp) : bv 3 :=
  Z_to_bv 3 (match op with FpMIN => 0 | FpMAX => 1 end).
Definition encode_fp_minmax fmt op (rd rs1 rs2 : freg_id) : word32 :=
  bv_concat 32 (fp_minmax_funct7 fmt)
    (bv_concat 25 rs2 (bv_concat 20 rs1 (bv_concat 15 (fp_minmax_funct3 op)
      (bv_concat 12 rd (Z_to_bv 7 0x53))))).

Local Ltac fp_minmax_low n m := rewrite (extract_concat_low n m) by lia.
Local Ltac fp_minmax_high n m := rewrite (extract_concat_high n m); apply extract_all.

Lemma encode_fp_minmax_opcode fmt op rd rs1 rs2 :
  bv_extract 0 7 (encode_fp_minmax fmt op rd rs1 rs2) = Z_to_bv 7 0x53.
Proof.
  unfold encode_fp_minmax. fp_minmax_low 7%N 25%N. fp_minmax_low 5%N 20%N.
  fp_minmax_low 5%N 15%N. fp_minmax_low 3%N 12%N. fp_minmax_low 5%N 7%N. apply extract_all.
Qed.

Lemma encode_fp_minmax_funct7 fmt op rd rs1 rs2 :
  bv_extract 25 7 (encode_fp_minmax fmt op rd rs1 rs2) = fp_minmax_funct7 fmt.
Proof. unfold encode_fp_minmax. fp_minmax_high 7%N 25%N. Qed.

Lemma encode_fp_minmax_funct3 fmt op rd rs1 rs2 :
  bv_extract 12 3 (encode_fp_minmax fmt op rd rs1 rs2) = fp_minmax_funct3 op.
Proof.
  unfold encode_fp_minmax. fp_minmax_low 7%N 25%N.
  fp_minmax_low 5%N 20%N. fp_minmax_low 5%N 15%N. fp_minmax_high 3%N 12%N.
Qed.

Lemma encode_fp_minmax_rs1 fmt op rd rs1 rs2 :
  bv_extract 15 5 (encode_fp_minmax fmt op rd rs1 rs2) = rs1.
Proof.
  unfold encode_fp_minmax. fp_minmax_low 7%N 25%N. fp_minmax_low 5%N 20%N. fp_minmax_high 5%N 15%N.
Qed.

Lemma encode_fp_minmax_rs2 fmt op rd rs1 rs2 :
  bv_extract 20 5 (encode_fp_minmax fmt op rd rs1 rs2) = rs2.
Proof. unfold encode_fp_minmax. fp_minmax_low 7%N 25%N. fp_minmax_high 5%N 20%N. Qed.

Lemma encode_fp_minmax_rd fmt op rd rs1 rs2 :
  bv_extract 7 5 (encode_fp_minmax fmt op rd rs1 rs2) = rd.
Proof.
  unfold encode_fp_minmax. fp_minmax_low 7%N 25%N.
  fp_minmax_low 5%N 20%N. fp_minmax_low 5%N 15%N. fp_minmax_low 3%N 12%N. fp_minmax_high 5%N 7%N.
Qed.

Local Lemma encode_fp_minmax_funct5 fmt op rd rs1 rs2 :
  bv_extract 27 5 (encode_fp_minmax fmt op rd rs1 rs2) = Z_to_bv 5 5.
Proof.
  pose proof (MemComposition.bv_extract_extract 2 5 25 7 32
    (encode_fp_minmax fmt op rd rs1 rs2) ltac:(lia)) as H.
  change (bv_extract 2 5 (bv_extract 25 7 (encode_fp_minmax fmt op rd rs1 rs2)) =
    bv_extract 27 5 (encode_fp_minmax fmt op rd rs1 rs2)) in H.
  rewrite <- H, encode_fp_minmax_funct7.
  destruct fmt; reflexivity.
Qed.

Local Lemma encode_fp_minmax_fmt fmt op rd rs1 rs2 :
  bv_extract 25 2 (encode_fp_minmax fmt op rd rs1 rs2) =
  Z_to_bv 2 (match fmt with Fp32 => 0 | Fp64 => 1 end).
Proof.
  pose proof (MemComposition.bv_extract_extract 0 2 25 7 32
    (encode_fp_minmax fmt op rd rs1 rs2) ltac:(lia)) as H.
  change (bv_extract 0 2 (bv_extract 25 7 (encode_fp_minmax fmt op rd rs1 rs2)) =
    bv_extract 25 2 (encode_fp_minmax fmt op rd rs1 rs2)) in H.
  rewrite <- H, encode_fp_minmax_funct7. destruct fmt; apply bv_eq; vm_compute; reflexivity.
Qed.

Lemma vm_decode_fp_minmax fmt op rd rs1 rs2 :
  decode32 (encode_fp_minmax fmt op rd rs1 rs2) = Some (I_FMinMax fmt op rd rs1 rs2).
Proof.
  unfold decode32. cbn beta zeta. rewrite encode_fp_minmax_opcode.
  change (bv_unsigned (Z_to_bv 7 0x53)) with 0x53.
  cbn beta iota zeta.
  rewrite encode_fp_minmax_fmt, encode_fp_minmax_funct5, encode_fp_minmax_funct3,
    encode_fp_minmax_rd, encode_fp_minmax_rs1, encode_fp_minmax_rs2.
  destruct fmt, op; reflexivity.
Qed.

Lemma encode_fp_minmax_low_two fmt op rd rs1 rs2 :
  bv_extract 0 2 (encode_fp_minmax fmt op rd rs1 rs2) = Z_to_bv 2 3.
Proof.
  rewrite <- (MemComposition.bv_extract_extract 0 2 0 7 32 _ ltac:(lia)).
  rewrite encode_fp_minmax_opcode. apply bv_eq. vm_compute. reflexivity.
Qed.
