(** * Raw-word reconstruction for BaseALU decoder inversion

    The decoder proof first inverts opcode/funct selectors.  These generic
    field lemmas rebuild the original word from those selected fields, so the
    final step does not depend on bitvector normalization over the whole word.
*)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge Bitfield DecodeEquiv_OpImm
  DecodeEquiv_ShiftImm MemComposition.

Open Scope Z_scope.

Local Lemma split_word_at n m (w : bv (n + m)) :
  bv_concat (n + m) (bv_extract m n w) (bv_extract 0 m w) = w.
Proof.
  apply bv_eq. rewrite concat_unsigned_add, bv_extract_unsigned, bv_extract_0_unsigned.
  rewrite Z.shiftr_div_pow2 by lia.
  unfold bv_wrap, bv_modulus.
  pose proof (bv_unsigned_in_range (n + m) w) as [Hlo Hhi].
  change (bv_unsigned w < 2 ^ Z.of_N (n + m)) in Hhi.
  rewrite N2Z.inj_add, Z.pow_add_r in Hhi by lia.
  assert (Hm : 0 < 2 ^ Z.of_N m) by (apply Z.pow_pos_nonneg; lia).
  assert (Hupper : bv_unsigned w / 2 ^ Z.of_N m < 2 ^ Z.of_N n).
  { apply Z.div_lt_upper_bound; [exact Hm |]. now rewrite Z.mul_comm. }
  rewrite Z.mod_small.
  - pose proof (Z.div_mod (bv_unsigned w) (2 ^ Z.of_N m) ltac:(lia)) as Heq.
    nia.
  - split; [now apply Z.div_pos | exact Hupper].
Qed.

Local Lemma split_word_prefix n m k (w : bv k) :
  bv_concat (n + m) (bv_extract m n w) (bv_extract 0 m w) = bv_extract 0 (n + m) w.
Proof.
  pose proof (split_word_at n m (bv_extract 0 (n + m) w)) as H.
  rewrite !MemComposition.bv_extract_extract in H by lia.
  exact H.
Qed.

Local Ltac join_word_slice n m w :=
  let H := fresh "Hjoin" in
  let width := eval compute in (n + m)%N in
  pose proof (split_word_prefix n m 32%N w) as H;
  change (bv_concat width (bv_extract m n w) (bv_extract 0 m w) =
    bv_extract 0 width w) in H;
  rewrite H; clear H.

Lemma scalar_base_alu_word_fields (w : word32) :
  bv_concat 32 (bv_extract 20 12 w)
    (bv_concat 20 (bv_extract 15 5 w)
      (bv_concat 15 (bv_extract 12 3 w)
        (bv_concat 12 (bv_extract 7 5 w) (bv_extract 0 7 w)))) = w.
Proof.
  assert (Hlow :
    bv_concat 20 (bv_extract 15 5 w)
      (bv_concat 15 (bv_extract 12 3 w)
        (bv_concat 12 (bv_extract 7 5 w) (bv_extract 0 7 w))) =
    bv_extract 0 20 w).
  { join_word_slice 5%N 7%N w.
    join_word_slice 3%N 12%N w.
    join_word_slice 5%N 15%N w.
    reflexivity. }
  rewrite Hlow.
  join_word_slice 12%N 20%N w.
  apply extract_all.
Qed.

Lemma scalar_base_alu_opimm_word_fields w (op : ST.iop) :
  bv_extract 0 7 w = Z_to_bv 7 0x13 ->
  bv_extract 12 3 w = iop_funct3 op ->
  w = encode_opimm op (bv_extract 20 12 w) (bv_extract 15 5 w) (bv_extract 7 5 w).
Proof.
  intros Hop Hfunct. pose proof (scalar_base_alu_word_fields w) as Hword.
  unfold encode_opimm. rewrite Hop, Hfunct in Hword. symmetry. exact Hword.
Qed.

Lemma scalar_base_alu_shiftimm_word_fields w (op : ST.sop) :
  bv_extract 0 7 w = Z_to_bv 7 0x13 ->
  bv_extract 12 3 w = sop_funct3 op ->
  bv_extract 26 6 w = sop_funct6 op ->
  w = encode_shiftimm op (bv_extract 20 6 w) (bv_extract 15 5 w) (bv_extract 7 5 w).
Proof.
  intros Hop Hfunct Hupper. symmetry.
  unfold encode_shiftimm. rewrite <- Hop, <- Hfunct, <- Hupper.
  join_word_slice 5%N 7%N w.
  join_word_slice 3%N 12%N w.
  join_word_slice 5%N 15%N w.
  join_word_slice 6%N 20%N w.
  join_word_slice 6%N 26%N w.
  apply extract_all.
Qed.

Lemma scalar_base_alu_addiw_word_fields w :
  bv_extract 0 7 w = Z_to_bv 7 0x1B ->
  bv_extract 12 3 w = Z_to_bv 3 0 ->
  w = encode_addiw (bv_extract 20 12 w) (bv_extract 15 5 w) (bv_extract 7 5 w).
Proof.
  intros Hop Hfunct. pose proof (scalar_base_alu_word_fields w) as Hword.
  unfold encode_addiw. rewrite Hop, Hfunct in Hword. symmetry. exact Hword.
Qed.

Lemma scalar_base_alu_shiftimm32_word_fields w (op : ST.sopw) :
  bv_extract 0 7 w = Z_to_bv 7 0x1B ->
  bv_extract 12 3 w = sopw_funct3 op ->
  bv_extract 25 7 w = sopw_funct7 op ->
  w = encode_shiftimm32 op (bv_extract 20 5 w) (bv_extract 15 5 w) (bv_extract 7 5 w).
Proof.
  intros Hop Hfunct Hupper. symmetry.
  unfold encode_shiftimm32. rewrite <- Hop, <- Hfunct, <- Hupper.
  join_word_slice 5%N 7%N w.
  join_word_slice 3%N 12%N w.
  join_word_slice 5%N 15%N w.
  join_word_slice 5%N 20%N w.
  join_word_slice 7%N 25%N w.
  apply extract_all.
Qed.
