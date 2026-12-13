(** * Canonical raw reconstruction of the seven base LOAD encodings *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import MemComposition ScalarAccessBaseAluRawDecode.

Open Scope Z_scope.

Theorem scalar_load_raw_decode raw w signed rd rs delta :
  bv_extract 0 7 raw = Z_to_bv 7 0x03 ->
  decode32 raw = Some (I_Load w signed rd rs delta) ->
  exists imm : bv 12,
    raw = encode_load w signed imm rs rd /\
    delta = sext64 imm /\ (w = W8 -> signed = true).
Proof.
  intros Hop Hdecode.
  assert (Hopcode : bv_unsigned (bv_extract 0 7 raw) = 0x03) by now rewrite Hop.
  unfold decode32 in Hdecode. cbn beta zeta in Hdecode. rewrite Hopcode in Hdecode.
  set (funct3 := bv_unsigned (bv_extract 12 3 raw)).
  assert (Hbound : 0 <= funct3 < 8) by exact (bv_unsigned_in_range 3 (bv_extract 12 3 raw)).
  assert (Hcases : funct3 = 0 \/ funct3 = 1 \/ funct3 = 2 \/ funct3 = 3 \/
                  funct3 = 4 \/ funct3 = 5 \/ funct3 = 6 \/ funct3 = 7) by lia.
  destruct Hcases as [Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]];
    unfold funct3 in Hf; rewrite Hf in Hdecode; try discriminate Hdecode.
  all: inversion Hdecode; subst w signed rd rs delta;
    exists (bv_extract 20 12 raw); split;
    [unfold encode_load; cbn beta zeta; symmetry; rewrite <- Hop;
     match goal with
     | |- bv_concat 32 _ (bv_concat 20 _ (bv_concat 15 ?field _)) = ?word =>
       assert (Hfield : bv_extract 12 3 word = field)
         by (apply bv_eq; rewrite Hf; reflexivity);
       rewrite <- Hfield; apply scalar_base_alu_word_fields
     end
    |split; [reflexivity|intros Heq; try discriminate Heq; reflexivity]].
Qed.
