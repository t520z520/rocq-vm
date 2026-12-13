(** * Raw completeness of the base OP and OP-32 decodes *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge Bitfield DecodeEquiv_Op
  DecodeEquiv_OpW DecodedBaseALU RvcBaseHalfwordFamilies ScalarAccessAtomicEncodingCoverage.

Open Scope Z_scope.

Local Ltac join_word_slice n m w :=
  let H := fresh "Hjoin" in
  let width := eval compute in (n + m)%N in
  pose proof (ScalarAccessAtomicEncodingCoverage.split_word_prefix n m 32%N w) as H;
  change (bv_concat width (bv_extract m n w) (bv_extract 0 m w) =
    bv_extract 0 width w) in H;
  rewrite H; clear H.

Local Lemma scalar_base_reg_word_fields (raw : word32) :
  bv_concat 32 (bv_extract 25 7 raw)
    (bv_concat 25 (bv_extract 20 5 raw)
      (bv_concat 20 (bv_extract 15 5 raw)
        (bv_concat 15 (bv_extract 12 3 raw)
          (bv_concat 12 (bv_extract 7 5 raw) (bv_extract 0 7 raw))))) = raw.
Proof.
  join_word_slice 5%N 7%N raw.
  join_word_slice 3%N 12%N raw.
  join_word_slice 5%N 15%N raw.
  join_word_slice 5%N 20%N raw.
  join_word_slice 7%N 25%N raw.
  apply extract_all.
Qed.

Lemma scalar_base_alu_op_word_fields raw op :
  bv_extract 0 7 raw = Z_to_bv 7 0x33 ->
  bv_extract 12 3 raw = rop_funct3 op ->
  bv_extract 25 7 raw = rop_funct7 op ->
  raw = encode_op op (bv_extract 15 5 raw) (bv_extract 20 5 raw) (bv_extract 7 5 raw).
Proof.
  intros Hop Hfunct Hupper. pose proof (scalar_base_reg_word_fields raw) as Hword.
  unfold encode_op. rewrite Hop, Hfunct, Hupper in Hword. symmetry. exact Hword.
Qed.

Lemma scalar_base_alu_op32_word_fields raw op :
  bv_extract 0 7 raw = Z_to_bv 7 0x3b ->
  bv_extract 12 3 raw = ropw_funct3 op ->
  bv_extract 25 7 raw = ropw_funct7 op ->
  raw = encode_opw op (bv_extract 15 5 raw) (bv_extract 20 5 raw) (bv_extract 7 5 raw).
Proof.
  intros Hop Hfunct Hupper. pose proof (scalar_base_reg_word_fields raw) as Hword.
  unfold encode_opw. rewrite Hop, Hfunct, Hupper in Hword. symmetry. exact Hword.
Qed.

Local Lemma source_reg_funct3_cases raw :
  let f := bv_unsigned (bv_extract 12 3 (raw : word32)) in
  f = 0 \/ f = 1 \/ f = 2 \/ f = 3 \/ f = 4 \/ f = 5 \/ f = 6 \/ f = 7.
Proof.
  intro f. pose proof (bv_unsigned_in_range 3 (bv_extract 12 3 raw)) as Hbound.
  change (0 <= f < 8) in Hbound. lia.
Qed.

Local Ltac source_reg_field_value H := apply bv_eq; rewrite H; reflexivity.

Local Ltac source_reg_reject_nonbase H :=
  repeat match type of H with
  | context [if ?test then _ else _] => destruct test; cbn beta iota zeta in H
  end;
  discriminate H.

Local Ltac source_op_witness raw Hop Hf Hupper Hdecode op :=
  inversion Hdecode; subst;
  exists (BaseReg op (bv_extract 15 5 raw) (bv_extract 20 5 raw));
  split;
  [apply scalar_base_alu_op_word_fields;
    [exact Hop|source_reg_field_value Hf|source_reg_field_value Hupper]
  |reflexivity].

Theorem scalar_base_alu_raw_op_complete raw op rd rs1 rs2 :
  bv_extract 0 7 raw = Z_to_bv 7 0x33 ->
  decode32 raw = Some (I_Op op rd rs1 rs2) ->
  exists c,
    raw = encode_base_alu c rd /\ vm_base_alu c rd = I_Op op rd rs1 rs2.
Proof.
  intros Hop Hdecode.
  assert (HopZ : bv_unsigned (bv_extract 0 7 raw) = 0x33) by now rewrite Hop.
  unfold decode32 in Hdecode. cbn beta zeta in Hdecode. rewrite HopZ in Hdecode.
  destruct (bool_decide (bv_unsigned (bv_extract 25 7 raw) = 0)) eqn:Hupper;
    cbn beta iota zeta in Hdecode.
  - apply bool_decide_eq_true_1 in Hupper.
    destruct (source_reg_funct3_cases raw) as [Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]];
      rewrite Hf in Hdecode; cbn beta iota zeta in Hdecode.
    + source_op_witness raw Hop Hf Hupper Hdecode ST.ADD.
    + source_op_witness raw Hop Hf Hupper Hdecode ST.SLL.
    + source_op_witness raw Hop Hf Hupper Hdecode ST.SLT.
    + source_op_witness raw Hop Hf Hupper Hdecode ST.SLTU.
    + source_op_witness raw Hop Hf Hupper Hdecode ST.XOR.
    + source_op_witness raw Hop Hf Hupper Hdecode ST.SRL.
    + source_op_witness raw Hop Hf Hupper Hdecode ST.OR.
    + source_op_witness raw Hop Hf Hupper Hdecode ST.AND.
  - destruct (bool_decide (bv_unsigned (bv_extract 25 7 raw) = 0x20)) eqn:Hsign;
      cbn beta iota zeta in Hdecode.
    + apply bool_decide_eq_true_1 in Hsign.
      destruct (source_reg_funct3_cases raw) as [Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]];
        rewrite Hf in Hdecode; cbn beta iota zeta in Hdecode; try discriminate Hdecode.
      * source_op_witness raw Hop Hf Hsign Hdecode ST.SUB.
      * source_op_witness raw Hop Hf Hsign Hdecode ST.SRA.
    + destruct (source_reg_funct3_cases raw) as [Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]];
      rewrite Hf in Hdecode; cbn beta iota zeta in Hdecode; source_reg_reject_nonbase Hdecode.
Qed.

Local Ltac source_op32_witness raw Hop Hf Hupper Hdecode op :=
  inversion Hdecode; subst;
  exists (BaseRegW op (bv_extract 15 5 raw) (bv_extract 20 5 raw));
  split;
  [apply scalar_base_alu_op32_word_fields;
    [exact Hop|source_reg_field_value Hf|source_reg_field_value Hupper]
  |reflexivity].

Theorem scalar_base_alu_raw_op32_complete raw op rd rs1 rs2 :
  bv_extract 0 7 raw = Z_to_bv 7 0x3b ->
  decode32 raw = Some (I_Op32 op rd rs1 rs2) ->
  exists c,
    raw = encode_base_alu c rd /\ vm_base_alu c rd = I_Op32 op rd rs1 rs2.
Proof.
  intros Hop Hdecode.
  assert (HopZ : bv_unsigned (bv_extract 0 7 raw) = 0x3b) by now rewrite Hop.
  unfold decode32 in Hdecode. cbn beta zeta in Hdecode. rewrite HopZ in Hdecode.
  destruct (bool_decide (bv_unsigned (bv_extract 25 7 raw) = 0)) eqn:Hupper;
    cbn beta iota zeta in Hdecode.
  - apply bool_decide_eq_true_1 in Hupper.
    destruct (source_reg_funct3_cases raw) as [Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]];
      rewrite Hf in Hdecode; cbn beta iota zeta in Hdecode; try discriminate Hdecode.
    + source_op32_witness raw Hop Hf Hupper Hdecode ST.ADDW.
    + source_op32_witness raw Hop Hf Hupper Hdecode ST.SLLW.
    + source_op32_witness raw Hop Hf Hupper Hdecode ST.SRLW.
  - destruct (bool_decide (bv_unsigned (bv_extract 25 7 raw) = 0x20)) eqn:Hsign;
      cbn beta iota zeta in Hdecode.
    + apply bool_decide_eq_true_1 in Hsign.
      destruct (source_reg_funct3_cases raw) as [Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]];
        rewrite Hf in Hdecode; cbn beta iota zeta in Hdecode; try discriminate Hdecode.
      * source_op32_witness raw Hop Hf Hsign Hdecode ST.SUBW.
      * source_op32_witness raw Hop Hf Hsign Hdecode ST.SRAW.
    + destruct (source_reg_funct3_cases raw) as [Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]];
      rewrite Hf in Hdecode; cbn beta iota zeta in Hdecode; source_reg_reject_nonbase Hdecode.
Qed.
