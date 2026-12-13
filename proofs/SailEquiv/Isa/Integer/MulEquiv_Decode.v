From Stdlib Require Import ZArith Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailWordOps Bitfield
  MulEquiv_Op.

Open Scope Z_scope.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

(* The M-extension RTYPE funct3 field.  Invalid shapes are given the
   architecturally unreachable `000` code; all theorems below assume the
   shape is one of the four legal ones via `vm_mulop m = Some op`. *)
Definition mul_funct3 (m : ST.mul_op) : bv 3 :=
  Z_to_bv 3
    (match m.(ST.mul_op_result_part), m.(ST.mul_op_signed_rs1), m.(ST.mul_op_signed_rs2) with
     | ST.Low, ST.Signed, ST.Signed => 0
     | ST.High, ST.Signed, ST.Signed => 1
     | ST.High, ST.Signed, ST.Unsigned => 2
     | ST.High, ST.Unsigned, ST.Unsigned => 3
     | _, _, _ => 0
     end).

Definition encode_mul (m : ST.mul_op) (rs1 rs2 rd : reg_id) : word32 :=
  bv_concat 32 (Z_to_bv 7 0x01)
    (bv_concat 25 rs2 (bv_concat 20 rs1 (bv_concat 15 (mul_funct3 m)
      (bv_concat 12 rd (Z_to_bv 7 0x33))))).

Local Ltac low_concat n m := rewrite (extract_concat_low n m) by lia.
Local Ltac high_concat n m := rewrite (extract_concat_high n m); apply extract_all.

Lemma encode_mul_opcode m rs1 rs2 rd :
  bv_extract 0 7 (encode_mul m rs1 rs2 rd) = Z_to_bv 7 0x33.
Proof.
  unfold encode_mul. low_concat 7%N 25%N. low_concat 5%N 20%N.
  low_concat 5%N 15%N. low_concat 3%N 12%N. low_concat 5%N 7%N.
  apply extract_all.
Qed.

Lemma encode_mul_rd m rs1 rs2 rd :
  bv_extract 7 5 (encode_mul m rs1 rs2 rd) = rd.
Proof.
  unfold encode_mul. low_concat 7%N 25%N. low_concat 5%N 20%N.
  low_concat 5%N 15%N. low_concat 3%N 12%N. high_concat 5%N 7%N.
Qed.

Lemma encode_mul_funct3 m rs1 rs2 rd :
  bv_extract 12 3 (encode_mul m rs1 rs2 rd) = mul_funct3 m.
Proof.
  unfold encode_mul. low_concat 7%N 25%N. low_concat 5%N 20%N.
  low_concat 5%N 15%N. high_concat 3%N 12%N.
Qed.

Lemma encode_mul_rs1 m rs1 rs2 rd :
  bv_extract 15 5 (encode_mul m rs1 rs2 rd) = rs1.
Proof.
  unfold encode_mul. low_concat 7%N 25%N. low_concat 5%N 20%N.
  high_concat 5%N 15%N.
Qed.

Lemma encode_mul_rs2 m rs1 rs2 rd :
  bv_extract 20 5 (encode_mul m rs1 rs2 rd) = rs2.
Proof. unfold encode_mul. low_concat 7%N 25%N. high_concat 5%N 20%N. Qed.

Lemma encode_mul_funct7 m rs1 rs2 rd :
  bv_extract 25 7 (encode_mul m rs1 rs2 rd) = Z_to_bv 7 0x01.
Proof. unfold encode_mul. high_concat 7%N 25%N. Qed.

(* The VM decoder agrees symbolically with the M-family encoding. *)
Theorem vm_decode_mul m op rs1 rs2 rd :
  vm_mulop m = Some op ->
  decode32 (encode_mul m rs1 rs2 rd) = Some (I_MulDiv op rd rs1 rs2).
Proof.
  intros H. unfold decode32.
  destruct m as [part s1 s2].
  destruct part; destruct s1; destruct s2; cbn [vm_mulop] in H.
  all: try discriminate H.
  all: inversion H; subst.
  all: cbn [ST.mul_op_result_part ST.mul_op_signed_rs1 ST.mul_op_signed_rs2
             mul_funct3].
  all: rewrite encode_mul_opcode; cbn iota.
  all: rewrite encode_mul_funct7.
  all: try (change (bv_unsigned (Z_to_bv 7 0x01)) with 0x01).
  all: cbn iota.
  all: rewrite encode_mul_funct3, encode_mul_rd, encode_mul_rs1, encode_mul_rs2.
  all: reflexivity.
Qed.

(* Sail's own funct3 codec for this family, both directions. *)
Lemma sail_encdec_mul_op_forwards_valid m op :
  vm_mulop m = Some op ->
  Sail.encdec_mul_op_forwards m = ST.returnM (mul_funct3 m).
Proof.
  intros H. destruct m as [part s1 s2].
  destruct part; destruct s1; destruct s2; cbn [vm_mulop] in H.
  all: try discriminate H.
  all: cbn [ST.mul_op_result_part ST.mul_op_signed_rs1 ST.mul_op_signed_rs2
             Sail.encdec_mul_op_forwards mul_funct3].
  all: reflexivity.
Qed.

Lemma sail_encdec_mul_op_backwards_valid m op :
  vm_mulop m = Some op ->
  Sail.encdec_mul_op_backwards (mul_funct3 m) = ST.returnM m.
Proof.
  intros H. destruct m as [part s1 s2].
  destruct part; destruct s1; destruct s2; cbn [vm_mulop] in H.
  all: try discriminate H.
  all: cbn [ST.mul_op_result_part ST.mul_op_signed_rs1 ST.mul_op_signed_rs2
             Sail.encdec_mul_op_backwards mul_funct3].
  all: reflexivity.
Qed.

Lemma sail_encdec_mul_op_matches_valid m op :
  vm_mulop m = Some op ->
  Sail.encdec_mul_op_forwards_matches m = true /\
  Sail.encdec_mul_op_backwards_matches (mul_funct3 m) = true.
Proof.
  intros H. destruct m as [part s1 s2].
  destruct part; destruct s1; destruct s2; cbn [vm_mulop] in H.
  all: try discriminate H.
  all: cbn [ST.mul_op_result_part ST.mul_op_signed_rs1 ST.mul_op_signed_rs2
             Sail.encdec_mul_op_forwards_matches
             Sail.encdec_mul_op_backwards_matches mul_funct3].
  all: split; reflexivity.
Qed.

(* The pure word produced by Sail's MUL encoding branch, after the
   extension-enable guard has been taken.  The guard itself is left
   explicit: it depends on `misa.M` at run time, unlike the RTYPE
   encodings handled by DecodeEquiv_Op. *)
Definition sail_mul_word_body (funct3 : bv 3) (rs1 rs2 rd : reg_id) : word32 :=
  bv_concat 32 (Z_to_bv 7 0x01)
    (bv_concat 25 rs2 (bv_concat 20 rs1 (bv_concat 15 funct3
      (bv_concat 12 rd (Z_to_bv 7 0x33))))).

Lemma sail_encode_mul_body_valid m op rs1 rs2 rd :
  vm_mulop m = Some op ->
  ST.Defs.bind (Sail.encdec_mul_op_forwards m)
    (fun funct3 => ST.returnM (sail_mul_word_body funct3 rs1 rs2 rd)) =
  ST.returnM (encode_mul m rs1 rs2 rd).
Proof.
  intros H. rewrite (sail_encdec_mul_op_forwards_valid m op H).
  unfold sail_mul_word_body, encode_mul, mul_funct3.
  destruct m as [part s1 s2].
  destruct part; destruct s1; destruct s2; cbn [vm_mulop] in H.
  all: try discriminate H.
  all: cbn [ST.mul_op_result_part ST.mul_op_signed_rs1 ST.mul_op_signed_rs2].
  all: reflexivity.
Qed.
