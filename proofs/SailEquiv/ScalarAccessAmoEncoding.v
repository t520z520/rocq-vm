(** * Symbolic AMO.W/D source encodings *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge Bitfield IrqEquivMtiComposition.

Open Scope Z_scope.

Definition scalar_amo_funct5_code (op : AmoOp) : Z :=
  match op with
  | AmoSwap => 0x01 | AmoAdd => 0x00 | AmoXor => 0x04
  | AmoAnd => 0x0C | AmoOr => 0x08 | AmoMin => 0x10
  | AmoMax => 0x14 | AmoMinu => 0x18 | AmoMaxu => 0x1C
  end.

Definition scalar_amo_funct3_code (aw : AtomicWidth) : Z :=
  match aw with AW4 => 2 | AW8 => 3 end.


Definition scalar_amo_word (aw : AtomicWidth) (op : AmoOp) (aq rl : bool) (rs1 rs2 rd : reg_id) : word32 :=
  bv_concat 32 (Z_to_bv 5 (scalar_amo_funct5_code op))
    (bv_concat 27 (Z_to_bv 1 (if aq then 1 else 0))
      (bv_concat 26 (Z_to_bv 1 (if rl then 1 else 0))
        (bv_concat 25 rs2
          (bv_concat 20 rs1
            (bv_concat 15 (Z_to_bv 3 (scalar_amo_funct3_code aw))
              (bv_concat 12 rd (Z_to_bv 7 0x2F))))))).

Local Ltac amo_low_concat n m := rewrite (extract_concat_low n m) by lia.
Local Ltac amo_high_concat n m := rewrite (extract_concat_high n m); apply extract_all.

Lemma scalar_amo_opcode aw op aq rl rs1 rs2 rd :
  bv_extract 0 7 (scalar_amo_word aw op aq rl rs1 rs2 rd) = Z_to_bv 7 0x2F.
Proof.
  unfold scalar_amo_word.
  amo_low_concat 5%N 27%N. amo_low_concat 1%N 26%N. amo_low_concat 1%N 25%N.
  amo_low_concat 5%N 20%N. amo_low_concat 5%N 15%N. amo_low_concat 3%N 12%N.
  amo_low_concat 5%N 7%N. apply extract_all.
Qed.

Lemma scalar_amo_rd aw op aq rl rs1 rs2 rd :
  bv_extract 7 5 (scalar_amo_word aw op aq rl rs1 rs2 rd) = rd.
Proof.
  unfold scalar_amo_word.
  amo_low_concat 5%N 27%N. amo_low_concat 1%N 26%N. amo_low_concat 1%N 25%N.
  amo_low_concat 5%N 20%N. amo_low_concat 5%N 15%N. amo_low_concat 3%N 12%N.
  amo_high_concat 5%N 7%N.
Qed.

Lemma scalar_amo_funct3 aw op aq rl rs1 rs2 rd :
  bv_extract 12 3 (scalar_amo_word aw op aq rl rs1 rs2 rd) = Z_to_bv 3 (scalar_amo_funct3_code aw).
Proof.
  unfold scalar_amo_word.
  amo_low_concat 5%N 27%N. amo_low_concat 1%N 26%N. amo_low_concat 1%N 25%N.
  amo_low_concat 5%N 20%N. amo_low_concat 5%N 15%N. amo_high_concat 3%N 12%N.
Qed.

Lemma scalar_amo_rs1 aw op aq rl rs1 rs2 rd :
  bv_extract 15 5 (scalar_amo_word aw op aq rl rs1 rs2 rd) = rs1.
Proof.
  unfold scalar_amo_word.
  amo_low_concat 5%N 27%N. amo_low_concat 1%N 26%N. amo_low_concat 1%N 25%N.
  amo_low_concat 5%N 20%N. amo_high_concat 5%N 15%N.
Qed.

Lemma scalar_amo_rs2 aw op aq rl rs1 rs2 rd :
  bv_extract 20 5 (scalar_amo_word aw op aq rl rs1 rs2 rd) = rs2.
Proof.
  unfold scalar_amo_word.
  amo_low_concat 5%N 27%N. amo_low_concat 1%N 26%N. amo_low_concat 1%N 25%N.
  amo_high_concat 5%N 20%N.
Qed.

Lemma scalar_amo_aq aw op aq rl rs1 rs2 rd :
  bv_extract 26 1 (scalar_amo_word aw op aq rl rs1 rs2 rd) = Z_to_bv 1 (if aq then 1 else 0).
Proof.
  unfold scalar_amo_word. amo_low_concat 5%N 27%N. amo_high_concat 1%N 26%N.
Qed.

Lemma scalar_amo_rl aw op aq rl rs1 rs2 rd :
  bv_extract 25 1 (scalar_amo_word aw op aq rl rs1 rs2 rd) = Z_to_bv 1 (if rl then 1 else 0).
Proof.
  unfold scalar_amo_word.
  amo_low_concat 5%N 27%N. amo_low_concat 1%N 26%N. amo_high_concat 1%N 25%N.
Qed.

Lemma scalar_amo_funct5 aw op aq rl rs1 rs2 rd :
  bv_extract 27 5 (scalar_amo_word aw op aq rl rs1 rs2 rd) = Z_to_bv 5 (scalar_amo_funct5_code op).
Proof. unfold scalar_amo_word. amo_high_concat 5%N 27%N. Qed.

Theorem scalar_amo_decode aw op aq rl rs1 rs2 rd :
  decode32 (scalar_amo_word aw op aq rl rs1 rs2 rd) =
    Some (I_AMO aw op aq rl rd rs1 rs2).
Proof.
  unfold decode32. cbn beta zeta.
  rewrite scalar_amo_opcode.
  change (bv_unsigned (Z_to_bv 7 0x2F)) with 0x2F. cbn iota.
  rewrite scalar_amo_funct3, scalar_amo_funct5.
  assert (Hw : bv_unsigned (Z_to_bv 3 (scalar_amo_funct3_code aw)) = scalar_amo_funct3_code aw).
  { destruct aw; apply eq_refl. }
  assert (Hop : bv_unsigned (Z_to_bv 5 (scalar_amo_funct5_code op)) = scalar_amo_funct5_code op).
  { destruct op; apply eq_refl. }
  rewrite Hw, Hop.
  destruct aw, op; cbn beta iota zeta delta [scalar_amo_funct3_code scalar_amo_funct5_code];
    cbn beta iota zeta;
    rewrite scalar_amo_rs1, scalar_amo_rs2, scalar_amo_rd;
    rewrite <- (bv_bit_extract_gen 32 26 1 _ 0), <- (bv_bit_extract_gen 32 25 1 _ 0) by lia;
    rewrite scalar_amo_aq, scalar_amo_rl;
    now destruct aq, rl.
Qed.
