From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require riscv_extras.
From RocqVMProofs.SailEquiv Require Import SailBridge XRegBridge.

Open Scope Z_scope.

(* Specialize the slice width to a numeral before removing the two casts.
   The proof uses decidable index equality, not the general Eqdep axiom. *)
Local Ltac solve_low_slice :=
  unfold subrange_vec_dec;
  rewrite autocast_refl;
  unfold to_word_idx;
  rewrite MachineWord.cast_idx_refl;
  reflexivity.

Lemma sail_low5 n (x : mword n) :
  subrange_vec_dec x 4 0 = bv_extract 0 5 x.
Proof. solve_low_slice. Qed.

Lemma sail_counter_cy_slice (x : mword 32) :
  subrange_vec_dec x 0 0 = bv_extract 0 1 x.
Proof. solve_low_slice. Qed.

Lemma sail_counter_ir_slice (x : mword 32) :
  subrange_vec_dec x 2 2 = bv_extract 2 1 x.
Proof. solve_low_slice. Qed.

Lemma sail_low6 n (x : mword n) :
  subrange_vec_dec x 5 0 = bv_extract 0 6 x.
Proof. solve_low_slice. Qed.

Lemma sail_low7 n (x : mword n) :
  subrange_vec_dec x 6 0 = bv_extract 0 7 x.
Proof. solve_low_slice. Qed.

Lemma sail_low15 n (x : mword n) :
  subrange_vec_dec x 14 0 = bv_extract 0 15 x.
Proof. solve_low_slice. Qed.

Lemma sail_low20 n (x : mword n) :
  subrange_vec_dec x 19 0 = bv_extract 0 20 x.
Proof. solve_low_slice. Qed.

Lemma sail_low32 n (x : mword n) :
  subrange_vec_dec x 31 0 = bv_extract 0 32 x.
Proof. solve_low_slice. Qed.

Lemma sail_slice_rd (x : mword 32) :
  subrange_vec_dec x 11 7 = bv_extract 7 5 x.
Proof. solve_low_slice. Qed.

Lemma sail_slice_funct3 (x : mword 32) :
  subrange_vec_dec x 14 12 = bv_extract 12 3 x.
Proof. solve_low_slice. Qed.

Lemma sail_slice_rs1 (x : mword 32) :
  subrange_vec_dec x 19 15 = bv_extract 15 5 x.
Proof. solve_low_slice. Qed.

Lemma sail_slice_rs2 (x : mword 32) :
  subrange_vec_dec x 24 20 = bv_extract 20 5 x.
Proof. solve_low_slice. Qed.

Lemma sail_slice_funct7 (x : mword 32) :
  subrange_vec_dec x 31 25 = bv_extract 25 7 x.
Proof. solve_low_slice. Qed.

Lemma sail_slice_imm12 (x : mword 32) :
  subrange_vec_dec x 31 20 = bv_extract 20 12 x.
Proof. solve_low_slice. Qed.

Lemma sail_shift_left n m (x : mword n) (k : mword m) :
  riscv_extras.shift_bits_left x k =
    bv_shiftl x (Z_to_bv (Z.to_N n) (bv_unsigned k)).
Proof.
  change (riscv_extras.shift_bits_left x k) with (@shiftl n x (@uint m k)).
  unfold shiftl, MachineWord.logical_shift_left, MachineWord.N_to_word, MachineWord.Z_idx.
  rewrite (sail_uint_unsigned m k), Z2N.id; [reflexivity|].
  apply (bv_unsigned_in_range _ k).
Qed.

Lemma sail_shift_right n m (x : mword n) (k : mword m) :
  riscv_extras.shift_bits_right x k =
    bv_shiftr x (Z_to_bv (Z.to_N n) (bv_unsigned k)).
Proof.
  change (riscv_extras.shift_bits_right x k) with (@shiftr n x (@uint m k)).
  unfold shiftr, MachineWord.logical_shift_right, MachineWord.N_to_word, MachineWord.Z_idx.
  rewrite (sail_uint_unsigned m k), Z2N.id; [reflexivity|].
  apply (bv_unsigned_in_range _ k).
Qed.

Lemma sail_shift_right_arith n m (x : mword n) (k : mword m) :
  Sail.shift_bits_right_arith x k =
    bv_ashiftr x (Z_to_bv (Z.to_N n) (bv_unsigned k)).
Proof.
  unfold Sail.shift_bits_right_arith.
  unfold arith_shiftr, MachineWord.arith_shift_right, MachineWord.N_to_word, MachineWord.Z_idx.
  rewrite (sail_uint_unsigned m k), Z2N.id; [reflexivity|].
  apply (bv_unsigned_in_range _ k).
Qed.
