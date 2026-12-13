(** * Symbolic source encoding and decoding of both RV64F/D move directions *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge Bitfield MemComposition.

Open Scope Z_scope.

Definition fp_move_fmt (fmt : FpWidth) : bv 2 :=
  Z_to_bv 2 (match fmt with Fp32 => 0 | Fp64 => 1 end).

Definition fp_move_funct5 (from_x : bool) : bv 5 :=
  Z_to_bv 5 (if from_x then 0x1E else 0x1C).

Definition fp_move_funct7 (fmt : FpWidth) (from_x : bool) : bv 7 :=
  bv_concat 7 (fp_move_funct5 from_x) (fp_move_fmt fmt).

Definition fp_move_imm12 (fmt : FpWidth) (from_x : bool) : bv 12 :=
  bv_concat 12 (fp_move_funct7 fmt from_x) (Z_to_bv 5 0).

Definition encode_fp_move fmt from_x (rd rs1 : bv 5) : word32 :=
  bv_concat 32 (fp_move_imm12 fmt from_x) (bv_concat 20 rs1
    (bv_concat 15 (Z_to_bv 3 0) (bv_concat 12 rd (Z_to_bv 7 0x53)))).

Local Ltac fp_move_low n m := rewrite (extract_concat_low n m) by lia.
Local Ltac fp_move_high n m := rewrite (extract_concat_high n m); apply extract_all.

Lemma encode_fp_move_opcode fmt from_x rd rs1 :
  bv_extract 0 7 (encode_fp_move fmt from_x rd rs1) = Z_to_bv 7 0x53.
Proof.
  unfold encode_fp_move. fp_move_low 12%N 20%N. fp_move_low 5%N 15%N.
  fp_move_low 3%N 12%N. fp_move_low 5%N 7%N. apply extract_all.
Qed.

Lemma encode_fp_move_imm12 fmt from_x rd rs1 :
  bv_extract 20 12 (encode_fp_move fmt from_x rd rs1) = fp_move_imm12 fmt from_x.
Proof. unfold encode_fp_move. fp_move_high 12%N 20%N. Qed.

Lemma encode_fp_move_funct7 fmt from_x rd rs1 :
  bv_extract 25 7 (encode_fp_move fmt from_x rd rs1) = fp_move_funct7 fmt from_x.
Proof.
  pose proof (MemComposition.bv_extract_extract 5 7 20 12 32
    (encode_fp_move fmt from_x rd rs1) ltac:(lia)) as H.
  change (bv_extract 5 7 (bv_extract 20 12 (encode_fp_move fmt from_x rd rs1)) =
    bv_extract 25 7 (encode_fp_move fmt from_x rd rs1)) in H.
  rewrite <- H, encode_fp_move_imm12. unfold fp_move_imm12. fp_move_high 7%N 5%N.
Qed.

Lemma encode_fp_move_funct3 fmt from_x rd rs1 :
  bv_extract 12 3 (encode_fp_move fmt from_x rd rs1) = Z_to_bv 3 0.
Proof.
  unfold encode_fp_move. fp_move_low 12%N 20%N.
  fp_move_low 5%N 15%N. fp_move_high 3%N 12%N.
Qed.

Lemma encode_fp_move_rs1 fmt from_x rd rs1 :
  bv_extract 15 5 (encode_fp_move fmt from_x rd rs1) = rs1.
Proof. unfold encode_fp_move. fp_move_low 12%N 20%N. fp_move_high 5%N 15%N. Qed.

Lemma encode_fp_move_rs2 fmt from_x rd rs1 :
  bv_extract 20 5 (encode_fp_move fmt from_x rd rs1) = Z_to_bv 5 0.
Proof.
  pose proof (MemComposition.bv_extract_extract 0 5 20 12 32
    (encode_fp_move fmt from_x rd rs1) ltac:(lia)) as H.
  change (bv_extract 0 5 (bv_extract 20 12 (encode_fp_move fmt from_x rd rs1)) =
    bv_extract 20 5 (encode_fp_move fmt from_x rd rs1)) in H.
  rewrite <- H, encode_fp_move_imm12. unfold fp_move_imm12.
  fp_move_low 7%N 5%N. apply extract_all.
Qed.

Lemma encode_fp_move_rd fmt from_x rd rs1 :
  bv_extract 7 5 (encode_fp_move fmt from_x rd rs1) = rd.
Proof.
  unfold encode_fp_move. fp_move_low 12%N 20%N. fp_move_low 5%N 15%N.
  fp_move_low 3%N 12%N. fp_move_high 5%N 7%N.
Qed.

Lemma encode_fp_move_funct5 fmt from_x rd rs1 :
  bv_extract 27 5 (encode_fp_move fmt from_x rd rs1) = fp_move_funct5 from_x.
Proof.
  pose proof (MemComposition.bv_extract_extract 2 5 25 7 32
    (encode_fp_move fmt from_x rd rs1) ltac:(lia)) as H.
  change (bv_extract 2 5 (bv_extract 25 7 (encode_fp_move fmt from_x rd rs1)) =
    bv_extract 27 5 (encode_fp_move fmt from_x rd rs1)) in H.
  rewrite <- H, encode_fp_move_funct7.
  unfold fp_move_funct7. fp_move_high 5%N 2%N.
Qed.

Lemma encode_fp_move_fmt fmt from_x rd rs1 :
  bv_extract 25 2 (encode_fp_move fmt from_x rd rs1) = fp_move_fmt fmt.
Proof.
  pose proof (MemComposition.bv_extract_extract 0 2 25 7 32
    (encode_fp_move fmt from_x rd rs1) ltac:(lia)) as H.
  change (bv_extract 0 2 (bv_extract 25 7 (encode_fp_move fmt from_x rd rs1)) =
    bv_extract 25 2 (encode_fp_move fmt from_x rd rs1)) in H.
  rewrite <- H, encode_fp_move_funct7.
  unfold fp_move_funct7. fp_move_low 5%N 2%N. apply extract_all.
Qed.

Definition scalar_fp_move_source_instr fmt (from_x : bool) (rd rs1 : bv 5) : Instr :=
  if from_x then I_FMvXToF fmt rd rs1 else I_FMvFToX fmt rd rs1.

Lemma vm_decode_fp_move fmt from_x rd rs1 :
  decode32 (encode_fp_move fmt from_x rd rs1) =
  Some (scalar_fp_move_source_instr fmt from_x rd rs1).
Proof.
  unfold decode32. cbn beta zeta. rewrite encode_fp_move_opcode.
  change (bv_unsigned (Z_to_bv 7 0x53)) with 0x53.
  cbn beta iota zeta.
  rewrite encode_fp_move_fmt, encode_fp_move_funct5, encode_fp_move_funct3,
    encode_fp_move_rd, encode_fp_move_rs1, encode_fp_move_rs2.
  destruct fmt, from_x; reflexivity.
Qed.

Lemma encode_fp_move_low_two fmt from_x rd rs1 :
  bv_extract 0 2 (encode_fp_move fmt from_x rd rs1) = Z_to_bv 2 3.
Proof.
  set (raw := encode_fp_move fmt from_x rd rs1).
  pose proof (MemComposition.bv_extract_extract 0 2 0 7 32 raw ltac:(lia)) as H.
  change (bv_extract 0 2 (bv_extract 0 7 raw) = bv_extract 0 2 raw) in H.
  rewrite <- H. unfold raw. rewrite encode_fp_move_opcode.
  apply bv_eq. vm_compute. reflexivity.
Qed.
