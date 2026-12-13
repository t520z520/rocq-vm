(** * Symbolic SC.D encoding and source decoder fields *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge Bitfield IrqEquivMtiComposition.

Open Scope Z_scope.

(** SC.D uses the AMO opcode, funct5 00011, funct3 011, with symbolic
    aq/rl and all three register fields. *)
Definition scalar_sc_d_word (aq rl : bool) (rs1 rs2 rd : reg_id) : word32 :=
  bv_concat 32 (Z_to_bv 5 3)
    (bv_concat 27 (Z_to_bv 1 (if aq then 1 else 0))
      (bv_concat 26 (Z_to_bv 1 (if rl then 1 else 0))
        (bv_concat 25 rs2
          (bv_concat 20 rs1
            (bv_concat 15 (Z_to_bv 3 3)
              (bv_concat 12 rd (Z_to_bv 7 0x2F))))))).

Local Ltac sc_low_concat n m := rewrite (extract_concat_low n m) by lia.
Local Ltac sc_high_concat n m := rewrite (extract_concat_high n m); apply extract_all.

Lemma scalar_sc_d_opcode aq rl rs1 rs2 rd :
  bv_extract 0 7 (scalar_sc_d_word aq rl rs1 rs2 rd) = Z_to_bv 7 0x2F.
Proof.
  unfold scalar_sc_d_word.
  sc_low_concat 5%N 27%N. sc_low_concat 1%N 26%N. sc_low_concat 1%N 25%N.
  sc_low_concat 5%N 20%N. sc_low_concat 5%N 15%N. sc_low_concat 3%N 12%N.
  sc_low_concat 5%N 7%N. apply extract_all.
Qed.

Lemma scalar_sc_d_rd aq rl rs1 rs2 rd :
  bv_extract 7 5 (scalar_sc_d_word aq rl rs1 rs2 rd) = rd.
Proof.
  unfold scalar_sc_d_word.
  sc_low_concat 5%N 27%N. sc_low_concat 1%N 26%N. sc_low_concat 1%N 25%N.
  sc_low_concat 5%N 20%N. sc_low_concat 5%N 15%N. sc_low_concat 3%N 12%N.
  sc_high_concat 5%N 7%N.
Qed.

Lemma scalar_sc_d_funct3 aq rl rs1 rs2 rd :
  bv_extract 12 3 (scalar_sc_d_word aq rl rs1 rs2 rd) = Z_to_bv 3 3.
Proof.
  unfold scalar_sc_d_word.
  sc_low_concat 5%N 27%N. sc_low_concat 1%N 26%N. sc_low_concat 1%N 25%N.
  sc_low_concat 5%N 20%N. sc_low_concat 5%N 15%N. sc_high_concat 3%N 12%N.
Qed.

Lemma scalar_sc_d_width_bits aq rl rs1 rs2 rd :
  bv_extract 12 2 (scalar_sc_d_word aq rl rs1 rs2 rd) = Z_to_bv 2 3.
Proof.
  unfold scalar_sc_d_word.
  sc_low_concat 5%N 27%N. sc_low_concat 1%N 26%N. sc_low_concat 1%N 25%N.
  sc_low_concat 5%N 20%N. sc_low_concat 5%N 15%N.
  rewrite (extract_concat_high 3%N 12%N) by lia. vm_compute. reflexivity.
Qed.

Lemma scalar_sc_d_rs1 aq rl rs1 rs2 rd :
  bv_extract 15 5 (scalar_sc_d_word aq rl rs1 rs2 rd) = rs1.
Proof.
  unfold scalar_sc_d_word.
  sc_low_concat 5%N 27%N. sc_low_concat 1%N 26%N. sc_low_concat 1%N 25%N.
  sc_low_concat 5%N 20%N. sc_high_concat 5%N 15%N.
Qed.

Lemma scalar_sc_d_rs2 aq rl rs1 rs2 rd :
  bv_extract 20 5 (scalar_sc_d_word aq rl rs1 rs2 rd) = rs2.
Proof.
  unfold scalar_sc_d_word.
  sc_low_concat 5%N 27%N. sc_low_concat 1%N 26%N. sc_low_concat 1%N 25%N.
  sc_high_concat 5%N 20%N.
Qed.

Lemma scalar_sc_d_aq aq rl rs1 rs2 rd :
  bv_extract 26 1 (scalar_sc_d_word aq rl rs1 rs2 rd) = Z_to_bv 1 (if aq then 1 else 0).
Proof.
  unfold scalar_sc_d_word. sc_low_concat 5%N 27%N. sc_high_concat 1%N 26%N.
Qed.

Lemma scalar_sc_d_rl aq rl rs1 rs2 rd :
  bv_extract 25 1 (scalar_sc_d_word aq rl rs1 rs2 rd) = Z_to_bv 1 (if rl then 1 else 0).
Proof.
  unfold scalar_sc_d_word.
  sc_low_concat 5%N 27%N. sc_low_concat 1%N 26%N. sc_high_concat 1%N 25%N.
Qed.

Lemma scalar_sc_d_funct5 aq rl rs1 rs2 rd :
  bv_extract 27 5 (scalar_sc_d_word aq rl rs1 rs2 rd) = Z_to_bv 5 3.
Proof. unfold scalar_sc_d_word. sc_high_concat 5%N 27%N. Qed.

Theorem scalar_sc_d_decode aq rl rs1 rs2 rd :
  decode32 (scalar_sc_d_word aq rl rs1 rs2 rd) =
    Some (I_SC AW8 aq rl rd rs1 rs2).
Proof.
  unfold decode32. cbn beta zeta.
  rewrite scalar_sc_d_opcode.
  change (bv_unsigned (Z_to_bv 7 0x2F)) with 0x2F. cbn iota.
  rewrite scalar_sc_d_funct3.
  change (bv_unsigned (Z_to_bv 3 3)) with 3. cbn iota.
  rewrite scalar_sc_d_funct5.
  change (bv_unsigned (Z_to_bv 5 3)) with 3.
  cbn beta iota zeta.
  rewrite scalar_sc_d_rs1, scalar_sc_d_rs2, scalar_sc_d_rd.
  rewrite <- (bv_bit_extract_gen 32 26 1 _ 0) by lia.
  rewrite <- (bv_bit_extract_gen 32 25 1 _ 0) by lia.
  rewrite scalar_sc_d_aq, scalar_sc_d_rl.
  now destruct aq, rl.
Qed.
