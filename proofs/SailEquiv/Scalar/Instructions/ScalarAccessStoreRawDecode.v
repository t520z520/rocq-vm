(** * Canonical raw reconstruction of the four base STORE encodings *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import Bitfield MemComposition
  ScalarAccessBaseRegisterDecodeComplete.

Open Scope Z_scope.

Definition scalar_raw_store_immediate (raw : word32) : bv 12 :=
  bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw).

Lemma scalar_store_raw_encode raw w :
  bv_extract 0 7 raw = Z_to_bv 7 0x23 ->
  bv_extract 12 3 raw = bv_concat 3 (Z_to_bv 1 0) (mem_width_bits w) ->
  encode_store w (scalar_raw_store_immediate raw) (bv_extract 15 5 raw) (bv_extract 20 5 raw) = raw.
Proof.
  intros Hop Hfunct. unfold encode_store, scalar_raw_store_immediate. cbn beta zeta.
  rewrite (extract_concat_high 7%N 5%N 7%N).
  rewrite (extract_concat_low 7%N 5%N 0%N 5%N) by lia.
  rewrite !extract_all, <- Hop, <- Hfunct.
  apply ScalarAccessBaseRegisterDecodeComplete.scalar_base_reg_word_fields.
Qed.

Theorem scalar_store_raw_decode raw w rs1 rs2 delta :
  bv_extract 0 7 raw = Z_to_bv 7 0x23 ->
  decode32 raw = Some (I_Store w rs1 rs2 delta) ->
  exists imm : bv 12, raw = encode_store w imm rs1 rs2 /\ delta = sext64 imm.
Proof.
  intros Hop Hdecode.
  assert (Hopcode : bv_unsigned (bv_extract 0 7 raw) = 0x23) by now rewrite Hop.
  unfold decode32 in Hdecode. cbn beta zeta in Hdecode. rewrite Hopcode in Hdecode.
  set (funct3 := bv_unsigned (bv_extract 12 3 raw)).
  assert (Hbound : 0 <= funct3 < 8) by exact (bv_unsigned_in_range 3 (bv_extract 12 3 raw)).
  assert (Hcases : funct3 = 0 \/ funct3 = 1 \/ funct3 = 2 \/ funct3 = 3 \/
                  funct3 = 4 \/ funct3 = 5 \/ funct3 = 6 \/ funct3 = 7) by lia.
  destruct Hcases as [Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]];
    unfold funct3 in Hf; rewrite Hf in Hdecode; try discriminate Hdecode.
  all: inversion Hdecode; subst w rs1 rs2 delta;
    exists (scalar_raw_store_immediate raw); split;
    [symmetry; apply scalar_store_raw_encode; [exact Hop|apply bv_eq; rewrite Hf; reflexivity]
    |reflexivity].
Qed.
