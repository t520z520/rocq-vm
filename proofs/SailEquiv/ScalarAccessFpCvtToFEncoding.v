(** * Symbolic instruction words for integer-to-FP and precision conversion *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge Bitfield MemComposition
  ScalarAccessFpBinaryDecode ScalarAccessFpCvtF2IEncoding.

Import ListNotations.
Open Scope Z_scope.

Definition fp_to_f_funct7 (funct : bv 5) (fmt : FpWidth) : bv 7 :=
  bv_concat 7 funct (fp_binary_fmt fmt).

Definition fp_to_f_imm12 funct (fmt : FpWidth) (rs2 : bv 5) : bv 12 :=
  bv_concat 12 (fp_to_f_funct7 funct fmt) rs2.

Definition encode_fp_to_f funct fmt rs2 rm (rd : freg_id) (rs1 : bv 5) : word32 :=
  bv_concat 32 (fp_to_f_imm12 funct fmt rs2)
    (bv_concat 20 rs1
      (bv_concat 15 (Sail.encdec_rounding_mode_forwards rm)
        (bv_concat 12 rd (Z_to_bv 7 0x53)))).

Local Ltac fp_to_f_low n m := rewrite (extract_concat_low n m) by lia.
Local Ltac fp_to_f_high n m := rewrite (extract_concat_high n m); apply extract_all.

Local Lemma encode_fp_to_f_opcode funct fmt rs2 rm rd rs1 :
  bv_extract 0 7 (encode_fp_to_f funct fmt rs2 rm rd rs1) = Z_to_bv 7 0x53.
Proof.
  unfold encode_fp_to_f. fp_to_f_low 12%N 20%N. fp_to_f_low 5%N 15%N.
  fp_to_f_low 3%N 12%N. fp_to_f_low 5%N 7%N. apply extract_all.
Qed.

Local Lemma encode_fp_to_f_imm12 funct fmt rs2 rm rd rs1 :
  bv_extract 20 12 (encode_fp_to_f funct fmt rs2 rm rd rs1) = fp_to_f_imm12 funct fmt rs2.
Proof. unfold encode_fp_to_f. fp_to_f_high 12%N 20%N. Qed.

Local Lemma encode_fp_to_f_funct7 funct fmt rs2 rm rd rs1 :
  bv_extract 25 7 (encode_fp_to_f funct fmt rs2 rm rd rs1) = fp_to_f_funct7 funct fmt.
Proof.
  pose proof (MemComposition.bv_extract_extract 5 7 20 12 32
    (encode_fp_to_f funct fmt rs2 rm rd rs1) ltac:(lia)) as H.
  change (bv_extract 5 7 (bv_extract 20 12 (encode_fp_to_f funct fmt rs2 rm rd rs1)) =
    bv_extract 25 7 (encode_fp_to_f funct fmt rs2 rm rd rs1)) in H.
  rewrite <- H, encode_fp_to_f_imm12. unfold fp_to_f_imm12. fp_to_f_high 7%N 5%N.
Qed.

Local Lemma encode_fp_to_f_fmt funct fmt rs2 rm rd rs1 :
  bv_extract 25 2 (encode_fp_to_f funct fmt rs2 rm rd rs1) = fp_binary_fmt fmt.
Proof.
  pose proof (MemComposition.bv_extract_extract 0 2 25 7 32
    (encode_fp_to_f funct fmt rs2 rm rd rs1) ltac:(lia)) as H.
  change (bv_extract 0 2 (bv_extract 25 7 (encode_fp_to_f funct fmt rs2 rm rd rs1)) =
    bv_extract 25 2 (encode_fp_to_f funct fmt rs2 rm rd rs1)) in H.
  rewrite <- H, encode_fp_to_f_funct7. unfold fp_to_f_funct7.
  fp_to_f_low 5%N 2%N. apply extract_all.
Qed.

Local Lemma encode_fp_to_f_funct5 funct fmt rs2 rm rd rs1 :
  bv_extract 27 5 (encode_fp_to_f funct fmt rs2 rm rd rs1) = funct.
Proof.
  pose proof (MemComposition.bv_extract_extract 2 5 25 7 32
    (encode_fp_to_f funct fmt rs2 rm rd rs1) ltac:(lia)) as H.
  change (bv_extract 2 5 (bv_extract 25 7 (encode_fp_to_f funct fmt rs2 rm rd rs1)) =
    bv_extract 27 5 (encode_fp_to_f funct fmt rs2 rm rd rs1)) in H.
  rewrite <- H, encode_fp_to_f_funct7. unfold fp_to_f_funct7.
  fp_to_f_high 5%N 2%N.
Qed.

Local Lemma encode_fp_to_f_rs2 funct fmt rs2 rm rd rs1 :
  bv_extract 20 5 (encode_fp_to_f funct fmt rs2 rm rd rs1) = rs2.
Proof.
  pose proof (MemComposition.bv_extract_extract 0 5 20 12 32
    (encode_fp_to_f funct fmt rs2 rm rd rs1) ltac:(lia)) as H.
  change (bv_extract 0 5 (bv_extract 20 12 (encode_fp_to_f funct fmt rs2 rm rd rs1)) =
    bv_extract 20 5 (encode_fp_to_f funct fmt rs2 rm rd rs1)) in H.
  rewrite <- H, encode_fp_to_f_imm12. unfold fp_to_f_imm12.
  fp_to_f_low 7%N 5%N. apply extract_all.
Qed.

Local Lemma encode_fp_to_f_rs1 funct fmt rs2 rm rd rs1 :
  bv_extract 15 5 (encode_fp_to_f funct fmt rs2 rm rd rs1) = rs1.
Proof. unfold encode_fp_to_f. fp_to_f_low 12%N 20%N. fp_to_f_high 5%N 15%N. Qed.

Local Lemma encode_fp_to_f_rm funct fmt rs2 rm rd rs1 :
  bv_extract 12 3 (encode_fp_to_f funct fmt rs2 rm rd rs1) = Sail.encdec_rounding_mode_forwards rm.
Proof.
  unfold encode_fp_to_f. fp_to_f_low 12%N 20%N. fp_to_f_low 5%N 15%N.
  fp_to_f_high 3%N 12%N.
Qed.

Local Lemma encode_fp_to_f_rd funct fmt rs2 rm rd rs1 :
  bv_extract 7 5 (encode_fp_to_f funct fmt rs2 rm rd rs1) = rd.
Proof.
  unfold encode_fp_to_f. fp_to_f_low 12%N 20%N. fp_to_f_low 5%N 15%N.
  fp_to_f_low 3%N 12%N. fp_to_f_high 5%N 7%N.
Qed.

Definition encode_fp_i2f fmt ifmt rm (rd : freg_id) (rs1 : reg_id) : word32 :=
  encode_fp_to_f (Z_to_bv 5 0x1A) fmt (fp_f2i_int_fmt ifmt) rm rd rs1.

Definition encode_fp_f2f fmt rm (rd rs1 : freg_id) : word32 :=
  encode_fp_to_f (Z_to_bv 5 0x08) fmt
    (Z_to_bv 5 (match fmt with Fp32 => 1 | Fp64 => 0 end)) rm rd rs1.

Local Ltac decode_fp_to_f :=
  unfold decode32; cbn beta zeta; rewrite encode_fp_to_f_opcode;
  change (bv_unsigned (Z_to_bv 7 0x53)) with 0x53; cbn beta iota zeta;
  rewrite encode_fp_to_f_fmt, encode_fp_to_f_funct5, encode_fp_to_f_rm,
    encode_fp_to_f_rd, encode_fp_to_f_rs1, encode_fp_to_f_rs2.

Lemma vm_decode_fp_i2f fmt ifmt rm rd rs1 :
  decode32 (encode_fp_i2f fmt ifmt rm rd rs1) =
  Some (I_FCvtIToF fmt ifmt (Sail.encdec_rounding_mode_forwards rm) rd rs1).
Proof.
  unfold encode_fp_i2f. decode_fp_to_f. destruct fmt, ifmt; reflexivity.
Qed.

Lemma vm_decode_fp_f2f fmt rm rd rs1 :
  decode32 (encode_fp_f2f fmt rm rd rs1) =
  Some (I_FCvtFF fmt (Sail.encdec_rounding_mode_forwards rm) rd rs1).
Proof.
  unfold encode_fp_f2f. decode_fp_to_f. destruct fmt; reflexivity.
Qed.
