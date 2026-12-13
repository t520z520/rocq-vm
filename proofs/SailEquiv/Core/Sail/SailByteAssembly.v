From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord TypeCasts Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge Bitfield.

Open Scope Z_scope.

Local Lemma bv0_unsigned (v : bv 0) : bv_unsigned v = 0.
Proof.
  pose proof (bv_unsigned_in_range 0 v) as Hv.
  change (0 <= bv_unsigned v < 1) in Hv. lia.
Qed.

Local Lemma concat_zero_hi n (z : bv 0) (v : bv n) :
  bv_concat n z v = v.
Proof.
  apply bv_eq. rewrite (concat_unsigned_add 0 n), bv0_unsigned, Z.mul_0_l, Z.add_0_l.
  reflexivity.
Qed.

Local Lemma concat_zero_lo n (v : bv n) (z : bv 0) :
  bv_concat n v z = v.
Proof.
  apply bv_eq. rewrite bv_concat_unsigned by now rewrite N.add_0_r.
  rewrite bv0_unsigned, Z.lor_0_r. apply Z.shiftl_0_r.
Qed.

Local Lemma split_digit x hi lo :
  0 < hi -> 0 < lo ->
  x mod (hi * lo) = ((x / lo) mod hi) * lo + x mod lo.
Proof.
  intros Hhi Hlo.
  set (q := x / lo).
  pose proof (Z.div_mod x lo ltac:(lia)) as Hd. fold q in Hd.
  pose proof (Z.div_mod q hi ltac:(lia)) as Hq.
  assert (Hx : x = q mod hi * lo + x mod lo + (q / hi) * (hi * lo)).
  { rewrite Hd at 1. rewrite Hq at 1. ring. }
  rewrite Hx at 1. rewrite Z.mod_add by nia.
  apply Z.mod_small.
  pose proof (Z.mod_pos_bound q hi Hhi).
  pose proof (Z.mod_pos_bound x lo Hlo). nia.
Qed.

(* Split a slice at any offset and join its two adjacent fields. The
   arithmetic carries are a Euclidean division identity, not computation
   of the symbolic bitvector payload. *)
Lemma extract_join n m start width (word : bv width) :
  bv_extract start (n + m) word =
  bv_concat (n + m) (bv_extract (start + m) n word) (bv_extract start m word).
Proof.
  apply bv_eq. rewrite concat_unsigned_add.
  rewrite !bv_extract_unsigned, !Z.shiftr_div_pow2 by lia.
  unfold bv_wrap, bv_modulus. rewrite !N2Z.inj_add, !Z.pow_add_r by lia.
  rewrite <- Z.div_div by (first [apply Z.pow_nonzero | apply Z.pow_pos_nonneg]; lia).
  apply split_digit; apply Z.pow_pos_nonneg; lia.
Qed.

Local Definition pack_le4 (b0 b1 b2 b3 : bv 8) : word32 :=
  bv_concat 32 b3 (bv_concat 24 b2 (bv_concat 16 b1 b0)).

Local Lemma pack_le4_extract (word : word32) :
  pack_le4 (bv_extract 0 8 word) (bv_extract 8 8 word)
    (bv_extract 16 8 word) (bv_extract 24 8 word) = word.
Proof.
  unfold pack_le4.
  rewrite <- (extract_join 8 8 0), <- (extract_join 8 16 0), <- (extract_join 8 24 0).
  apply extract_all.
Qed.

Local Ltac normalize_sail_update :=
  unfold update_subrange_vec_dec;
  rewrite !autocast_refl;
  unfold to_word_idx;
  rewrite !MachineWord.cast_idx_refl;
  unfold MachineWord.update_slice, MachineWord.slice.

(* Extracting the already-written bytes after each iteration avoids
   reducing any symbolic bitvector arithmetic or dependent vector proof. *)
Local Lemma four_slice_updates (initial : word32) (b0 b1 b2 b3 : bv 8) :
  @update_subrange_vec_dec 32
    (@update_subrange_vec_dec 32
       (@update_subrange_vec_dec 32
          (@update_subrange_vec_dec 32 initial 7 0 b0) 15 8 b1) 23 16 b2) 31 24 b3 =
  pack_le4 b0 b1 b2 b3.
Proof.
  normalize_sail_update.
  rewrite concat_zero_hi.
  (* Normalize only the retained low part of each previous update. *)
  rewrite (extract_concat_low 8 24), extract_all by (vm_compute; congruence).
  rewrite (extract_concat_low 16 16), extract_all by (vm_compute; congruence).
  rewrite (extract_concat_low 24 8), extract_all by (vm_compute; congruence).
  rewrite concat_zero_lo. reflexivity.
Qed.

Theorem sail_from_bytes_le4_roundtrip (word : word32) :
  Sail.from_bytes_le 4 (@ST.Defs.bytes_of_bv 4 word) = word.
Proof.
  change (@update_subrange_vec_dec 32
    (@update_subrange_vec_dec 32
       (@update_subrange_vec_dec 32
          (@update_subrange_vec_dec 32 (Sail.zeros' 32) 7 0 (bv_extract 0 8 word))
          15 8 (bv_extract 8 8 word)) 23 16 (bv_extract 16 8 word)) 31 24
          (bv_extract 24 8 word) = word).
  rewrite four_slice_updates. apply pack_le4_extract.
Qed.

Lemma sail_update_full32 (initial word : word32) :
  @update_subrange_vec_dec 32 initial 31 0 word = word.
Proof.
  normalize_sail_update.
  change (bv_concat 32 (bv_extract 32 0 initial) (bv_concat 32 word (bv_extract 0 0 initial)) = word).
  now rewrite concat_zero_hi, concat_zero_lo.
Qed.

Theorem sail_from_bytes_le2_roundtrip (word : word16) :
  Sail.from_bytes_le 2 (@ST.Defs.bytes_of_bv 2 word) = word.
Proof.
  change (@update_subrange_vec_dec 16
    (@update_subrange_vec_dec 16 (Sail.zeros' 16) 7 0 (bv_extract 0 8 word))
    15 8 (bv_extract 8 8 word) = word).
  normalize_sail_update. rewrite concat_zero_hi.
  rewrite (extract_concat_low 8 8), extract_all by (vm_compute; congruence).
  rewrite concat_zero_lo.
  rewrite <- (extract_join 8 8 0). apply extract_all.
Qed.

Theorem sail_from_bytes_le1_roundtrip (word : byte) :
  Sail.from_bytes_le 1 (@ST.Defs.bytes_of_bv 1 word) = word.
Proof.
  change (@update_subrange_vec_dec 8 (Sail.zeros' 8) 7 0 (bv_extract 0 8 word) = word).
  normalize_sail_update. now rewrite concat_zero_hi, concat_zero_lo, extract_all.
Qed.

Theorem sail_from_bytes_le8_roundtrip (word : word64) :
  Sail.from_bytes_le 8 (@ST.Defs.bytes_of_bv 8 word) = word.
Proof.
  change (@update_subrange_vec_dec 64
    (@update_subrange_vec_dec 64
     (@update_subrange_vec_dec 64
      (@update_subrange_vec_dec 64
       (@update_subrange_vec_dec 64
        (@update_subrange_vec_dec 64
         (@update_subrange_vec_dec 64
          (@update_subrange_vec_dec 64 (Sail.zeros' 64) 7 0 (bv_extract 0 8 word))
          15 8 (bv_extract 8 8 word))
         23 16 (bv_extract 16 8 word))
        31 24 (bv_extract 24 8 word))
       39 32 (bv_extract 32 8 word))
      47 40 (bv_extract 40 8 word))
     55 48 (bv_extract 48 8 word))
    63 56 (bv_extract 56 8 word) = word).
  normalize_sail_update. rewrite concat_zero_hi.
  rewrite (extract_concat_low 8 56), extract_all by (vm_compute; congruence).
  rewrite (extract_concat_low 16 48), extract_all by (vm_compute; congruence).
  rewrite (extract_concat_low 24 40), extract_all by (vm_compute; congruence).
  rewrite (extract_concat_low 32 32), extract_all by (vm_compute; congruence).
  rewrite (extract_concat_low 40 24), extract_all by (vm_compute; congruence).
  rewrite (extract_concat_low 48 16), extract_all by (vm_compute; congruence).
  rewrite (extract_concat_low 56 8), extract_all by (vm_compute; congruence).
  rewrite concat_zero_lo.
  rewrite <- (extract_join 8 8 0), <- (extract_join 8 16 0), <- (extract_join 8 24 0),
    <- (extract_join 8 32 0), <- (extract_join 8 40 0), <- (extract_join 8 48 0),
    <- (extract_join 8 56 0).
  apply extract_all.
Qed.

Lemma sail_scalar_width_index (w : AccessWidth) :
  (Z.to_N (8 * width_bytes_Z w) = 8 * Z.to_N (width_bytes_Z w))%N.
Proof. destruct w; reflexivity. Qed.

Corollary sail_from_bytes_le_scalar_roundtrip (w : AccessWidth)
    (word : mword (8 * width_bytes_Z w)) :
  Sail.from_bytes_le (width_bytes_Z w)
    (@ST.Defs.bytes_of_bv (width_bytes_Z w)
      (cast_N (T := bv) word (sail_scalar_width_index w))) = word.
Proof.
  destruct w; rewrite cast_N_refl;
    [apply sail_from_bytes_le1_roundtrip | apply sail_from_bytes_le2_roundtrip |
     apply sail_from_bytes_le4_roundtrip | apply sail_from_bytes_le8_roundtrip].
Qed.
