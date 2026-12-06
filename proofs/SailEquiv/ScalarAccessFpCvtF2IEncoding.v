(** * Symbolic RV64F/D FCVT.F-to-X instruction encoding *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge Bitfield MemComposition
  ScalarAccessFpBinaryDecode.

Import ListNotations.
Open Scope Z_scope.

Definition fp_f2i_int_fmt (ifmt : FpIntFmt) : bv 5 :=
  Z_to_bv 5 (match ifmt with FmtI32 => 0 | FmtU32 => 1 | FmtI64 => 2 | FmtU64 => 3 end).

Definition fp_f2i_funct7 (fmt : FpWidth) : bv 7 :=
  bv_concat 7 (Z_to_bv 5 0x18) (fp_binary_fmt fmt).

Definition fp_f2i_imm12 (fmt : FpWidth) (ifmt : FpIntFmt) : bv 12 :=
  bv_concat 12 (fp_f2i_funct7 fmt) (fp_f2i_int_fmt ifmt).

Definition encode_fp_f2i fmt ifmt rm (rd : reg_id) (rs1 : freg_id) : word32 :=
  bv_concat 32 (fp_f2i_imm12 fmt ifmt)
    (bv_concat 20 rs1
      (bv_concat 15 (Sail.encdec_rounding_mode_forwards rm)
        (bv_concat 12 rd (Z_to_bv 7 0x53)))).

Local Ltac fp_f2i_low n m := rewrite (extract_concat_low n m) by lia.
Local Ltac fp_f2i_high n m := rewrite (extract_concat_high n m); apply extract_all.

Lemma encode_fp_f2i_opcode fmt ifmt rm rd rs1 :
  bv_extract 0 7 (encode_fp_f2i fmt ifmt rm rd rs1) = Z_to_bv 7 0x53.
Proof.
  unfold encode_fp_f2i. fp_f2i_low 12%N 20%N. fp_f2i_low 5%N 15%N.
  fp_f2i_low 3%N 12%N. fp_f2i_low 5%N 7%N. apply extract_all.
Qed.

Lemma encode_fp_f2i_imm12 fmt ifmt rm rd rs1 :
  bv_extract 20 12 (encode_fp_f2i fmt ifmt rm rd rs1) = fp_f2i_imm12 fmt ifmt.
Proof. unfold encode_fp_f2i. fp_f2i_high 12%N 20%N. Qed.

Lemma encode_fp_f2i_funct7 fmt ifmt rm rd rs1 :
  bv_extract 25 7 (encode_fp_f2i fmt ifmt rm rd rs1) = fp_f2i_funct7 fmt.
Proof.
  pose proof (MemComposition.bv_extract_extract 5 7 20 12 32
    (encode_fp_f2i fmt ifmt rm rd rs1) ltac:(lia)) as H.
  change (bv_extract 5 7 (bv_extract 20 12 (encode_fp_f2i fmt ifmt rm rd rs1)) =
    bv_extract 25 7 (encode_fp_f2i fmt ifmt rm rd rs1)) in H.
  rewrite <- H, encode_fp_f2i_imm12. unfold fp_f2i_imm12. fp_f2i_high 7%N 5%N.
Qed.

Lemma encode_fp_f2i_fmt fmt ifmt rm rd rs1 :
  bv_extract 25 2 (encode_fp_f2i fmt ifmt rm rd rs1) = fp_binary_fmt fmt.
Proof.
  pose proof (MemComposition.bv_extract_extract 0 2 25 7 32
    (encode_fp_f2i fmt ifmt rm rd rs1) ltac:(lia)) as H.
  change (bv_extract 0 2 (bv_extract 25 7 (encode_fp_f2i fmt ifmt rm rd rs1)) =
    bv_extract 25 2 (encode_fp_f2i fmt ifmt rm rd rs1)) in H.
  rewrite <- H, encode_fp_f2i_funct7. unfold fp_f2i_funct7.
  fp_f2i_low 5%N 2%N. apply extract_all.
Qed.

Lemma encode_fp_f2i_funct5 fmt ifmt rm rd rs1 :
  bv_extract 27 5 (encode_fp_f2i fmt ifmt rm rd rs1) = Z_to_bv 5 0x18.
Proof.
  pose proof (MemComposition.bv_extract_extract 2 5 25 7 32
    (encode_fp_f2i fmt ifmt rm rd rs1) ltac:(lia)) as H.
  change (bv_extract 2 5 (bv_extract 25 7 (encode_fp_f2i fmt ifmt rm rd rs1)) =
    bv_extract 27 5 (encode_fp_f2i fmt ifmt rm rd rs1)) in H.
  rewrite <- H, encode_fp_f2i_funct7. unfold fp_f2i_funct7.
  fp_f2i_high 5%N 2%N.
Qed.

Lemma encode_fp_f2i_rs2 fmt ifmt rm rd rs1 :
  bv_extract 20 5 (encode_fp_f2i fmt ifmt rm rd rs1) = fp_f2i_int_fmt ifmt.
Proof.
  pose proof (MemComposition.bv_extract_extract 0 5 20 12 32
    (encode_fp_f2i fmt ifmt rm rd rs1) ltac:(lia)) as H.
  change (bv_extract 0 5 (bv_extract 20 12 (encode_fp_f2i fmt ifmt rm rd rs1)) =
    bv_extract 20 5 (encode_fp_f2i fmt ifmt rm rd rs1)) in H.
  rewrite <- H, encode_fp_f2i_imm12. unfold fp_f2i_imm12.
  fp_f2i_low 7%N 5%N. apply extract_all.
Qed.

Lemma encode_fp_f2i_rs1 fmt ifmt rm rd rs1 :
  bv_extract 15 5 (encode_fp_f2i fmt ifmt rm rd rs1) = rs1.
Proof. unfold encode_fp_f2i. fp_f2i_low 12%N 20%N. fp_f2i_high 5%N 15%N. Qed.

Lemma encode_fp_f2i_rm fmt ifmt rm rd rs1 :
  bv_extract 12 3 (encode_fp_f2i fmt ifmt rm rd rs1) = Sail.encdec_rounding_mode_forwards rm.
Proof.
  unfold encode_fp_f2i. fp_f2i_low 12%N 20%N. fp_f2i_low 5%N 15%N.
  fp_f2i_high 3%N 12%N.
Qed.

Lemma encode_fp_f2i_rd fmt ifmt rm rd rs1 :
  bv_extract 7 5 (encode_fp_f2i fmt ifmt rm rd rs1) = rd.
Proof.
  unfold encode_fp_f2i. fp_f2i_low 12%N 20%N. fp_f2i_low 5%N 15%N.
  fp_f2i_low 3%N 12%N. fp_f2i_high 5%N 7%N.
Qed.

Lemma vm_decode_fp_f2i fmt ifmt rm rd rs1 :
  decode32 (encode_fp_f2i fmt ifmt rm rd rs1) =
  Some (I_FCvtFToI fmt ifmt (Sail.encdec_rounding_mode_forwards rm) rd rs1).
Proof.
  unfold decode32. cbn beta zeta. rewrite encode_fp_f2i_opcode.
  change (bv_unsigned (Z_to_bv 7 0x53)) with 0x53. cbn beta iota zeta.
  rewrite encode_fp_f2i_fmt, encode_fp_f2i_funct5, encode_fp_f2i_rm,
    encode_fp_f2i_rd, encode_fp_f2i_rs1, encode_fp_f2i_rs2.
  destruct fmt, ifmt; reflexivity.
Qed.

(** The decoder equation turns any generated fetch result carrying
    [decode32 raw] into the conversion instruction consumed by the board
    wrapper. *)
Lemma scalar_fp_f2i_encoded_fetch cfg h txns raw tlb ic fmt ifmt rm rd rs1 :
  raw = encode_fp_f2i fmt ifmt rm rd rs1 ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
  fetch_instr_direct cfg h txns
    (FetchOk 4 raw
      (Some (I_FCvtFToI fmt ifmt (Sail.encdec_rounding_mode_forwards rm) rd rs1))
      tlb ic).
Proof.
  intros Hraw Hfetch. subst raw. rewrite vm_decode_fp_f2i in Hfetch. exact Hfetch.
Qed.
