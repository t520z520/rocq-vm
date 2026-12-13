(** * Raw completeness of the base OP-IMM and OP-IMM-32 decodes *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge DecodeEquiv_OpImm DecodeEquiv_ShiftImm
  DecodedBaseALU RvcBaseHalfwordFamilies ScalarAccessBaseAluRawDecode.

Open Scope Z_scope.

Local Lemma source_funct3_cases raw :
  let f := bv_unsigned (bv_extract 12 3 (raw : word32)) in
  f = 0 \/ f = 1 \/ f = 2 \/ f = 3 \/ f = 4 \/ f = 5 \/ f = 6 \/ f = 7.
Proof.
  intro f. pose proof (bv_unsigned_in_range 3 (bv_extract 12 3 raw)) as Hbound.
  change (0 <= f < 8) in Hbound. lia.
Qed.

Local Ltac source_field_value H := apply bv_eq; rewrite H; reflexivity.

Local Ltac source_decode_only_arithmetic H :=
  repeat match type of H with
  | context [if ?test then _ else _] => destruct test; cbn beta iota zeta in H
  end;
  discriminate H.

Local Ltac source_opimm_witness raw Hop Hf Hdecode sop :=
  inversion Hdecode; subst;
  exists (BaseImm sop (bv_extract 20 12 raw) (bv_extract 15 5 raw));
  split; [apply scalar_base_alu_opimm_word_fields; [exact Hop|source_field_value Hf]|reflexivity].

Local Ltac source_shiftimm_witness raw Hop Hf Hu Hdecode sop :=
  inversion Hdecode; subst;
  exists (BaseShift sop (bv_extract 20 6 raw) (bv_extract 15 5 raw));
  split; [apply scalar_base_alu_shiftimm_word_fields; [exact Hop|source_field_value Hf|source_field_value Hu]|reflexivity].

Theorem scalar_base_alu_raw_opimm_complete raw op rd rs imm :
  bv_extract 0 7 raw = Z_to_bv 7 0x13 ->
  decode32 raw = Some (I_OpImm op rd rs imm) ->
  exists c,
    raw = encode_base_alu c rd /\ vm_base_alu c rd = I_OpImm op rd rs imm.
Proof.
  intros Hop Hdecode.
  assert (HopZ : bv_unsigned (bv_extract 0 7 raw) = 0x13) by now rewrite Hop.
  unfold decode32 in Hdecode. cbn beta zeta in Hdecode. rewrite HopZ in Hdecode.
  destruct (source_funct3_cases raw) as [Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]];
    rewrite Hf in Hdecode; cbn beta iota zeta in Hdecode.
  - source_opimm_witness raw Hop Hf Hdecode ST.ADDI.
  - destruct (bool_decide (bv_unsigned (bv_extract 26 6 raw) = 0)) eqn:Hupper.
    + apply bool_decide_eq_true_1 in Hupper.
      source_shiftimm_witness raw Hop Hf Hupper Hdecode ST.SLLI.
    + source_decode_only_arithmetic Hdecode.
  - source_opimm_witness raw Hop Hf Hdecode ST.SLTI.
  - source_opimm_witness raw Hop Hf Hdecode ST.SLTIU.
  - source_opimm_witness raw Hop Hf Hdecode ST.XORI.
  - destruct (bool_decide (bv_unsigned (bv_extract 26 6 raw) = 0)) eqn:Hupper.
    + apply bool_decide_eq_true_1 in Hupper.
      source_shiftimm_witness raw Hop Hf Hupper Hdecode ST.SRLI.
    + destruct (bool_decide (bv_unsigned (bv_extract 26 6 raw) = 0x10)) eqn:Hsign.
      * apply bool_decide_eq_true_1 in Hsign.
        source_shiftimm_witness raw Hop Hf Hsign Hdecode ST.SRAI.
      * source_decode_only_arithmetic Hdecode.
  - source_opimm_witness raw Hop Hf Hdecode ST.ORI.
  - source_opimm_witness raw Hop Hf Hdecode ST.ANDI.
Qed.

Local Ltac source_shiftimm32_witness raw Hop Hf Hu Hdecode sop :=
  inversion Hdecode; subst;
  exists (BaseShiftW sop (bv_extract 20 5 raw) (bv_extract 15 5 raw));
  split; [apply scalar_base_alu_shiftimm32_word_fields; [exact Hop|source_field_value Hf|source_field_value Hu]|reflexivity].

Theorem scalar_base_alu_raw_opimm32_complete raw op rd rs imm :
  bv_extract 0 7 raw = Z_to_bv 7 0x1b ->
  decode32 raw = Some (I_OpImm32 op rd rs imm) ->
  exists c,
    raw = encode_base_alu c rd /\ vm_base_alu c rd = I_OpImm32 op rd rs imm.
Proof.
  intros Hop Hdecode.
  assert (HopZ : bv_unsigned (bv_extract 0 7 raw) = 0x1b) by now rewrite Hop.
  unfold decode32 in Hdecode. cbn beta zeta in Hdecode. rewrite HopZ in Hdecode.
  destruct (source_funct3_cases raw) as [Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]];
    rewrite Hf in Hdecode; cbn beta iota zeta in Hdecode; try discriminate Hdecode.
  - inversion Hdecode; subst.
    exists (BaseAddIW (bv_extract 20 12 raw) (bv_extract 15 5 raw)).
    split; [apply scalar_base_alu_addiw_word_fields; [exact Hop|source_field_value Hf]|reflexivity].
  - destruct (bool_decide (bv_unsigned (bv_extract 25 7 raw) = 0)) eqn:Hupper.
    + apply bool_decide_eq_true_1 in Hupper.
      source_shiftimm32_witness raw Hop Hf Hupper Hdecode ST.SLLIW.
    + source_decode_only_arithmetic Hdecode.
  - destruct (bool_decide (bv_unsigned (bv_extract 25 7 raw) = 0)) eqn:Hupper.
    + apply bool_decide_eq_true_1 in Hupper.
      source_shiftimm32_witness raw Hop Hf Hupper Hdecode ST.SRLIW.
    + destruct (bool_decide (bv_unsigned (bv_extract 25 7 raw) = 0x20)) eqn:Hsign.
      * apply bool_decide_eq_true_1 in Hsign.
        source_shiftimm32_witness raw Hop Hf Hsign Hdecode ST.SRAIW.
      * source_decode_only_arithmetic Hdecode.
Qed.
