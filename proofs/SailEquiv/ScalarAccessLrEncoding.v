From Stdlib Require Import ZArith Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge Bitfield IrqEquivMtiComposition.

Open Scope Z_scope.
Module ST := sail_riscv_types.
Module Sail := sail_riscv.

(** LR.D uses the R-type AMO layout.  The two ordering bits and both
    register fields remain symbolic; rs2 is fixed to x0. *)
Definition scalar_lr_d_word (aq rl : bool) (rs1 rd : reg_id) : word32 :=
  bv_concat 32 (Z_to_bv 5 2)
    (bv_concat 27 (Z_to_bv 1 (if aq then 1 else 0))
      (bv_concat 26 (Z_to_bv 1 (if rl then 1 else 0))
        (bv_concat 25 (Z_to_bv 5 0)
          (bv_concat 20 rs1
            (bv_concat 15 (Z_to_bv 3 3)
              (bv_concat 12 rd (Z_to_bv 7 0x2F))))))).

Local Ltac low_concat n m := rewrite (extract_concat_low n m) by lia.
Local Ltac high_concat n m := rewrite (extract_concat_high n m); apply extract_all.

Lemma scalar_lr_d_opcode aq rl rs1 rd :
  bv_extract 0 7 (scalar_lr_d_word aq rl rs1 rd) = Z_to_bv 7 0x2F.
Proof.
  unfold scalar_lr_d_word.
  low_concat 5%N 27%N. low_concat 1%N 26%N. low_concat 1%N 25%N.
  low_concat 5%N 20%N. low_concat 5%N 15%N. low_concat 3%N 12%N.
  low_concat 5%N 7%N. apply extract_all.
Qed.

Lemma scalar_lr_d_rd aq rl rs1 rd :
  bv_extract 7 5 (scalar_lr_d_word aq rl rs1 rd) = rd.
Proof.
  unfold scalar_lr_d_word.
  low_concat 5%N 27%N. low_concat 1%N 26%N. low_concat 1%N 25%N.
  low_concat 5%N 20%N. low_concat 5%N 15%N. low_concat 3%N 12%N.
  high_concat 5%N 7%N.
Qed.

Lemma scalar_lr_d_funct3 aq rl rs1 rd :
  bv_extract 12 3 (scalar_lr_d_word aq rl rs1 rd) = Z_to_bv 3 3.
Proof.
  unfold scalar_lr_d_word.
  low_concat 5%N 27%N. low_concat 1%N 26%N. low_concat 1%N 25%N.
  low_concat 5%N 20%N. low_concat 5%N 15%N. high_concat 3%N 12%N.
Qed.

Lemma scalar_lr_d_width_bits aq rl rs1 rd :
  bv_extract 12 2 (scalar_lr_d_word aq rl rs1 rd) = Z_to_bv 2 3.
Proof.
  unfold scalar_lr_d_word.
  low_concat 5%N 27%N. low_concat 1%N 26%N. low_concat 1%N 25%N.
  low_concat 5%N 20%N. low_concat 5%N 15%N.
  rewrite (extract_concat_high 3%N 12%N) by lia.
  vm_compute. reflexivity.
Qed.

Lemma scalar_lr_d_rs1 aq rl rs1 rd :
  bv_extract 15 5 (scalar_lr_d_word aq rl rs1 rd) = rs1.
Proof.
  unfold scalar_lr_d_word.
  low_concat 5%N 27%N. low_concat 1%N 26%N. low_concat 1%N 25%N.
  low_concat 5%N 20%N. high_concat 5%N 15%N.
Qed.

Lemma scalar_lr_d_rs2 aq rl rs1 rd :
  bv_extract 20 5 (scalar_lr_d_word aq rl rs1 rd) = Z_to_bv 5 0.
Proof.
  unfold scalar_lr_d_word.
  low_concat 5%N 27%N. low_concat 1%N 26%N. low_concat 1%N 25%N.
  high_concat 5%N 20%N.
Qed.

Lemma scalar_lr_d_aq aq rl rs1 rd :
  bv_extract 26 1 (scalar_lr_d_word aq rl rs1 rd) = Z_to_bv 1 (if aq then 1 else 0).
Proof.
  unfold scalar_lr_d_word.
  low_concat 5%N 27%N. high_concat 1%N 26%N.
Qed.

Lemma scalar_lr_d_rl aq rl rs1 rd :
  bv_extract 25 1 (scalar_lr_d_word aq rl rs1 rd) = Z_to_bv 1 (if rl then 1 else 0).
Proof.
  unfold scalar_lr_d_word.
  low_concat 5%N 27%N. low_concat 1%N 26%N.
  high_concat 1%N 25%N.
Qed.

Lemma scalar_lr_d_funct5 aq rl rs1 rd :
  bv_extract 27 5 (scalar_lr_d_word aq rl rs1 rd) = Z_to_bv 5 2.
Proof.
  unfold scalar_lr_d_word. high_concat 5%N 27%N.
Qed.

Theorem scalar_lr_d_decode aq rl rs1 rd :
  decode32 (scalar_lr_d_word aq rl rs1 rd) = Some (I_LR AW8 aq rl rd rs1).
Proof.
  unfold decode32. cbn beta zeta.
  rewrite scalar_lr_d_opcode.
  change (bv_unsigned (Z_to_bv 7 0x2F)) with 0x2F. cbn iota.
  rewrite scalar_lr_d_funct3.
  change (bv_unsigned (Z_to_bv 3 3)) with 3. cbn iota.
  rewrite scalar_lr_d_funct5, scalar_lr_d_rs2.
  change (bv_unsigned (Z_to_bv 5 2)) with 2.
  change (bv_unsigned (Z_to_bv 5 0)) with 0.
  cbn beta iota zeta.
  rewrite scalar_lr_d_rs1, scalar_lr_d_rd.
  rewrite <- (bv_bit_extract_gen 32 26 1 _ 0) by lia.
  rewrite <- (bv_bit_extract_gen 32 25 1 _ 0) by lia.
  rewrite scalar_lr_d_aq, scalar_lr_d_rl.
  now destruct aq, rl.
Qed.

(** Generated encdec's LR arm checks these slices (high to low): funct5
    [31:27] : 5 bits, rs2 [24:20] : 5 bits, width [13:12] : 2 bits,
    and opcode [6:0] : 7 bits. It separately requires bit 14 = 0;
    aq/rl and rs1/rd are extracted as 1/5/5/5-bit fields. *)
Lemma scalar_lr_d_sail_arm_fields aq rl rs1 rd :
  bv_extract 27 5 (scalar_lr_d_word aq rl rs1 rd) = Z_to_bv 5 2 /\
  bv_extract 20 5 (scalar_lr_d_word aq rl rs1 rd) = Z_to_bv 5 0 /\
  bv_extract 12 2 (scalar_lr_d_word aq rl rs1 rd) = Z_to_bv 2 3 /\
  bv_extract 0 7 (scalar_lr_d_word aq rl rs1 rd) = Z_to_bv 7 0x2F.
Proof.
  repeat split.
  - exact (scalar_lr_d_funct5 aq rl rs1 rd).
  - exact (scalar_lr_d_rs2 aq rl rs1 rd).
  - exact (scalar_lr_d_width_bits aq rl rs1 rd).
  - exact (scalar_lr_d_opcode aq rl rs1 rd).
Qed.

(** In the generated configuration the extension-support branch is
    statically true, so LR decoding does not need to read misa.A. *)
Lemma scalar_lr_d_zalrsc_enabled :
  Sail.currentlyEnabled ST.Ext_Zalrsc = ST.returnM true.
Proof. vm_compute. reflexivity. Qed.

Lemma scalar_lr_d_sail_width_is_8 :
  Sail.width_enc_backwards (Z_to_bv 2 3) = 8.
Proof. vm_compute. reflexivity. Qed.
