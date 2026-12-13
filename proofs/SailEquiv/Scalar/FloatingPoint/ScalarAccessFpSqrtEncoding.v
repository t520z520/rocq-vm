(** * Word encoding and source decoding of FSQRT.S and FSQRT.D *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge Bitfield MemComposition ScalarAccessFpBinaryDecode.

Open Scope Z_scope.

Definition fp_sqrt_funct7 (fmt : FpWidth) : bv 7 :=
  bv_concat 7 (Z_to_bv 5 0x0B) (fp_binary_fmt fmt).

Definition fp_sqrt_imm12 (fmt : FpWidth) : bv 12 :=
  bv_concat 12 (fp_sqrt_funct7 fmt) (Z_to_bv 5 0).

Definition encode_fp_sqrt fmt rm (rd rs1 : freg_id) : word32 :=
  bv_concat 32 (fp_sqrt_imm12 fmt) (bv_concat 20 rs1
    (bv_concat 15 (Sail.encdec_rounding_mode_forwards rm) (bv_concat 12 rd (Z_to_bv 7 0x53)))).

Local Ltac fp_sqrt_low n m := rewrite (extract_concat_low n m) by lia.
Local Ltac fp_sqrt_high n m := rewrite (extract_concat_high n m); apply extract_all.

Lemma encode_fp_sqrt_opcode fmt rm rd rs1 :
  bv_extract 0 7 (encode_fp_sqrt fmt rm rd rs1) = Z_to_bv 7 0x53.
Proof.
  unfold encode_fp_sqrt. fp_sqrt_low 12%N 20%N. fp_sqrt_low 5%N 15%N.
  fp_sqrt_low 3%N 12%N. fp_sqrt_low 5%N 7%N. apply extract_all.
Qed.

Lemma encode_fp_sqrt_imm12 fmt rm rd rs1 :
  bv_extract 20 12 (encode_fp_sqrt fmt rm rd rs1) = fp_sqrt_imm12 fmt.
Proof. unfold encode_fp_sqrt. fp_sqrt_high 12%N 20%N. Qed.

Lemma encode_fp_sqrt_funct7 fmt rm rd rs1 :
  bv_extract 25 7 (encode_fp_sqrt fmt rm rd rs1) = fp_sqrt_funct7 fmt.
Proof.
  pose proof (MemComposition.bv_extract_extract 5 7 20 12 32
    (encode_fp_sqrt fmt rm rd rs1) ltac:(lia)) as H.
  change (bv_extract 5 7 (bv_extract 20 12 (encode_fp_sqrt fmt rm rd rs1)) =
    bv_extract 25 7 (encode_fp_sqrt fmt rm rd rs1)) in H.
  rewrite <- H, encode_fp_sqrt_imm12. unfold fp_sqrt_imm12. fp_sqrt_high 7%N 5%N.
Qed.

Lemma encode_fp_sqrt_funct3 fmt rm rd rs1 :
  bv_extract 12 3 (encode_fp_sqrt fmt rm rd rs1) = Sail.encdec_rounding_mode_forwards rm.
Proof.
  unfold encode_fp_sqrt. fp_sqrt_low 12%N 20%N.
  fp_sqrt_low 5%N 15%N. fp_sqrt_high 3%N 12%N.
Qed.

Lemma encode_fp_sqrt_rs1 fmt rm rd rs1 :
  bv_extract 15 5 (encode_fp_sqrt fmt rm rd rs1) = rs1.
Proof. unfold encode_fp_sqrt. fp_sqrt_low 12%N 20%N. fp_sqrt_high 5%N 15%N. Qed.

Lemma encode_fp_sqrt_rs2 fmt rm rd rs1 :
  bv_extract 20 5 (encode_fp_sqrt fmt rm rd rs1) = Z_to_bv 5 0.
Proof.
  pose proof (MemComposition.bv_extract_extract 0 5 20 12 32
    (encode_fp_sqrt fmt rm rd rs1) ltac:(lia)) as H.
  change (bv_extract 0 5 (bv_extract 20 12 (encode_fp_sqrt fmt rm rd rs1)) =
    bv_extract 20 5 (encode_fp_sqrt fmt rm rd rs1)) in H.
  rewrite <- H, encode_fp_sqrt_imm12. unfold fp_sqrt_imm12.
  fp_sqrt_low 7%N 5%N. apply extract_all.
Qed.

Lemma encode_fp_sqrt_rd fmt rm rd rs1 :
  bv_extract 7 5 (encode_fp_sqrt fmt rm rd rs1) = rd.
Proof.
  unfold encode_fp_sqrt. fp_sqrt_low 12%N 20%N. fp_sqrt_low 5%N 15%N.
  fp_sqrt_low 3%N 12%N. fp_sqrt_high 5%N 7%N.
Qed.

Lemma encode_fp_sqrt_funct5 fmt rm rd rs1 :
  bv_extract 27 5 (encode_fp_sqrt fmt rm rd rs1) = (Z_to_bv 5 0x0B).
Proof.
  pose proof (MemComposition.bv_extract_extract 2 5 25 7 32
    (encode_fp_sqrt fmt rm rd rs1) ltac:(lia)) as H.
  change (bv_extract 2 5 (bv_extract 25 7 (encode_fp_sqrt fmt rm rd rs1)) =
    bv_extract 27 5 (encode_fp_sqrt fmt rm rd rs1)) in H.
  rewrite <- H, encode_fp_sqrt_funct7.
  unfold fp_sqrt_funct7. fp_sqrt_high 5%N 2%N.
Qed.

Lemma encode_fp_sqrt_fmt fmt rm rd rs1 :
  bv_extract 25 2 (encode_fp_sqrt fmt rm rd rs1) = fp_binary_fmt fmt.
Proof.
  pose proof (MemComposition.bv_extract_extract 0 2 25 7 32
    (encode_fp_sqrt fmt rm rd rs1) ltac:(lia)) as H.
  change (bv_extract 0 2 (bv_extract 25 7 (encode_fp_sqrt fmt rm rd rs1)) =
    bv_extract 25 2 (encode_fp_sqrt fmt rm rd rs1)) in H.
  rewrite <- H, encode_fp_sqrt_funct7.
  unfold fp_sqrt_funct7. fp_sqrt_low 5%N 2%N. apply extract_all.
Qed.

Lemma vm_decode_fp_sqrt fmt rm rd rs1 :
  decode32 (encode_fp_sqrt fmt rm rd rs1) =
  Some (I_FSqrt fmt (Sail.encdec_rounding_mode_forwards rm) rd rs1).
Proof.
  unfold decode32. cbn beta zeta. rewrite encode_fp_sqrt_opcode.
  change (bv_unsigned (Z_to_bv 7 0x53)) with 0x53.
  cbn beta iota zeta.
  rewrite encode_fp_sqrt_fmt, encode_fp_sqrt_funct5, encode_fp_sqrt_funct3,
    encode_fp_sqrt_rd, encode_fp_sqrt_rs1, encode_fp_sqrt_rs2.
  destruct fmt; reflexivity.
Qed.

Lemma fp_sqrt_rounding_code_matches rm :
  Sail.encdec_rounding_mode_backwards_matches (Sail.encdec_rounding_mode_forwards rm) = true.
Proof. destruct rm; reflexivity. Qed.

Lemma fp_sqrt_rounding_code_decode rm :
  Sail.encdec_rounding_mode_backwards (Sail.encdec_rounding_mode_forwards rm) = ST.returnM rm.
Proof. destruct rm; reflexivity. Qed.
