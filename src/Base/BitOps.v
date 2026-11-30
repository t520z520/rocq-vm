From Stdlib Require Import ZArith List Bool.
From stdpp Require Import base numbers bitvector.definitions bitvector.tactics.
From RocqVM.Base Require Import Types.

Open Scope Z_scope.

(** * Bitvector Slicing, Extension, and Byte-Serialization Helpers *)

(** Test bit [i] (0-indexed from LSB) of a bitvector. *)
Definition bv_bit {n : N} (b : bv n) (i : N) : bool :=
  Z.testbit (bv_unsigned b) (Z.of_N i).

(** Extract inclusive bit slice [hi : lo] of width [hi - lo + 1]. *)
Definition bv_slice {n : N} (hi lo : N) (b : bv n) : bv (hi - lo + 1) :=
  bv_extract lo (hi - lo + 1) b.

(** Set bit [i] of a bitvector to [v]. *)
Definition bv_set_bit {n : N} (b : bv n) (i : N) (v : bool) : bv n :=
  let mask := Z.shiftl 1 (Z.of_N i) in
  if v then Z_to_bv n (Z.lor (bv_unsigned b) mask)
  else Z_to_bv n (Z.land (bv_unsigned b) (Z.lnot mask)).

(** Replace bits [lo + w - 1 : lo] in [dst] with [src]. *)
Definition bv_set_field {n w : N} (dst : bv n) (lo : N) (src : bv w) : bv n :=
  let mask := Z.shiftl (Z.ones (Z.of_N w)) (Z.of_N lo) in
  let cleared := Z.land (bv_unsigned dst) (Z.lnot mask) in
  let shifted := Z.shiftl (bv_unsigned src) (Z.of_N lo) in
  Z_to_bv n (Z.lor cleared shifted).

(** Zero-extend / sign-extend to 64 bits. *)
Definition zext64 {n : N} (b : bv n) : word64 := bv_zero_extend 64 b.
Definition sext64 {n : N} (b : bv n) : word64 := bv_sign_extend 64 b.
Definition zext32 {n : N} (b : bv n) : word32 := bv_zero_extend 32 b.
Definition sext32 {n : N} (b : bv n) : word32 := bv_sign_extend 32 b.

(** Convert [w] low bytes of a 64-bit word to a little-endian list of bytes. *)
Definition word_to_le_bytes (w : AccessWidth) (v : word64) : list byte :=
  bv_to_little_endian (width_bytes_Z w) 8 (bv_unsigned v).

(** Assemble a little-endian list of bytes into a zero-extended 64-bit word. *)
Definition le_bytes_to_word64 (bs : list byte) : word64 :=
  Z_to_bv 64 (little_endian_to_bv 8 bs).

(** Assemble a little-endian list of bytes into a sign-extended 64-bit word
    for load width [w]. *)
Definition le_bytes_to_sext64 (w : AccessWidth) (bs : list byte) : word64 :=
  let raw := little_endian_to_bv 8 bs in
  match w with
  | W1 => bv_sign_extend 64 (Z_to_bv 8 raw)
  | W2 => bv_sign_extend 64 (Z_to_bv 16 raw)
  | W4 => bv_sign_extend 64 (Z_to_bv 32 raw)
  | W8 => Z_to_bv 64 raw
  end.

(** Mask out bits outside [mask] when updating a WARL register:
    keeps old bits where [mask = 0], takes new bits where [mask = 1]. *)
Definition bv_masked_write {n : N} (old_v new_v mask : bv n) : bv n :=
  bv_or (bv_and old_v (bv_not mask)) (bv_and new_v mask).
