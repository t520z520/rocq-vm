(** * Symbolic source FENCE.I decode and field projections *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import Bitfield ScalarAccessBoardFenceIFieldsDecode.

Open Scope Z_scope.

Local Definition packed_fencei (imm : bv 12) (rs rd : bv 5) : word32 :=
  bv_concat 32 imm (bv_concat 20 rs (bv_concat 15 (Z_to_bv 3 1)
    (bv_concat 12 rd (Z_to_bv 7 0x0f)))).

Local Lemma scalar_fencei_fields_word_packed imm rs rd :
  scalar_fencei_fields_word imm rs rd = packed_fencei imm rs rd.
Proof.
  unfold scalar_fencei_fields_word.
  replace (0x100f + 2 ^ 20 * bv_unsigned imm + 2 ^ 15 * bv_unsigned rs + 2 ^ 7 * bv_unsigned rd)
    with (bv_unsigned (packed_fencei imm rs rd)).
  - apply Z_to_bv_bv_unsigned.
  - unfold packed_fencei.
    rewrite (concat_unsigned_add 12 20), (concat_unsigned_add 5 15),
      (concat_unsigned_add 3 12), (concat_unsigned_add 5 7).
    change (bv_unsigned imm * 1048576 + (bv_unsigned rs * 32768 +
      (1 * 4096 + (bv_unsigned rd * 128 + 15))) =
      4111 + 1048576 * bv_unsigned imm + 32768 * bv_unsigned rs + 128 * bv_unsigned rd).
    lia.
Qed.

Theorem scalar_fencei_fields_projections imm rs rd :
  let word := scalar_fencei_fields_word imm rs rd in
  bv_extract 0 7 word = Z_to_bv 7 0x0f /\
  bv_extract 7 5 word = rd /\
  bv_extract 12 3 word = Z_to_bv 3 1 /\
  bv_extract 15 5 word = rs /\
  bv_extract 20 12 word = imm.
Proof.
  cbv zeta.
  rewrite scalar_fencei_fields_word_packed. unfold packed_fencei.
  repeat split.
  - rewrite (extract_concat_low 12 20), (extract_concat_low 5 15),
      (extract_concat_low 3 12), (extract_concat_low 5 7) by lia.
    apply extract_all.
  - rewrite (extract_concat_low 12 20), (extract_concat_low 5 15),
      (extract_concat_low 3 12) by lia.
    rewrite (extract_concat_high 5 7). apply extract_all.
  - rewrite (extract_concat_low 12 20), (extract_concat_low 5 15) by lia.
    rewrite (extract_concat_high 3 12). apply extract_all.
  - rewrite (extract_concat_low 12 20) by lia.
    rewrite (extract_concat_high 5 15). apply extract_all.
  - rewrite (extract_concat_high 12 20). apply extract_all.
Qed.

Theorem scalar_fencei_fields_source_decode imm rs rd :
  decode32 (scalar_fencei_fields_word imm rs rd) = Some I_FenceI.
Proof.
  destruct (scalar_fencei_fields_projections imm rs rd) as (Hop & _ & Hfn & _).
  unfold decode32. cbn beta zeta. rewrite Hop, Hfn. reflexivity.
Qed.
