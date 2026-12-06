(** * The virtual read loop packs two fragments in little-endian order *)
From Stdlib Require Import List ZArith Lia Ring.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVMProofs.SailEquiv Require Import SailBridge Bitfield SailByteAssembly
  ScalarAccessVirtualRead ScalarAccessReadRam ScalarAccessReadBytes.

Open Scope Z_scope.

Lemma scalar_read_join_fragments_concat (w : AccessWidth) first
    (low : mword (8 * first)) (high : mword (8 * (width_bytes_Z w - first))) :
  0 < first < width_bytes_Z w ->
  scalar_read_join_fragments (width_bytes_Z w) first low high =
  bv_concat (Z.to_N (8 * width_bytes_Z w)) high low.
Proof.
  intro Hfirst.
  assert (Hbound : width_bytes_Z w <= 8) by (destruct w; cbv [width_bytes_Z width_bytes]; lia).
  assert (Hcases : first = 1 \/ first = 2 \/ first = 3 \/ first = 4 \/
    first = 5 \/ first = 6 \/ first = 7) by lia.
  destruct Hcases as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]];
    destruct w; try solve [exfalso; cbv [width_bytes_Z width_bytes] in Hfirst; lia].
  all: lazymatch goal with
  | |- scalar_read_join_fragments ?width ?first ?low ?high = ?rhs =>
    let total := eval vm_compute in (8 * width) in
    let lo := eval vm_compute in (8 * first) in
    let hi := eval vm_compute in (total - lo) in
    let upper := eval vm_compute in (total - 1) in
    let lower := eval vm_compute in (lo - 1) in
    let packed := constr:(@update_subrange_vec_dec total
      (@update_subrange_vec_dec total (Sail.zeros' total) lower 0 low) upper lo high) in
    change (packed = rhs);
    unfold update_subrange_vec_dec;
    rewrite !autocast_refl; unfold to_word_idx;
    rewrite !MachineWord.cast_idx_refl;
    unfold MachineWord.update_slice, MachineWord.slice;
    rewrite SailByteAssembly.concat_zero_hi;
    let low_bits := eval vm_compute in (Z.to_N lo) in
    let high_bits := eval vm_compute in (Z.to_N hi) in
    rewrite (extract_concat_low high_bits low_bits), extract_all by (vm_compute; congruence);
    rewrite SailByteAssembly.concat_zero_lo;
    reflexivity
  end.
Qed.

Theorem scalar_read_join_fragments_bytes (w : AccessWidth) first
    (low : mword (8 * first)) (high : mword (8 * (width_bytes_Z w - first)))
    (low_bytes high_bytes : list byte) :
  0 < first < width_bytes_Z w ->
  Z.of_nat (length low_bytes) = first ->
  bv_unsigned low = little_endian_to_bv 8 low_bytes ->
  bv_unsigned high = little_endian_to_bv 8 high_bytes ->
  scalar_read_join_fragments (width_bytes_Z w) first low high =
  Z_to_bv _ (little_endian_to_bv 8 (low_bytes ++ high_bytes)).
Proof.
  intros Hfirst Hlen Hlow Hhigh.
  rewrite scalar_read_join_fragments_concat by exact Hfirst.
  apply bv_eq. rewrite bv_concat_unsigned.
  2: { unfold MachineWord.Z_idx. apply N2Z.inj.
       rewrite N2Z.inj_add, !Z2N.id by lia. lia. }
  rewrite lor_shift_add, Z2N.id by lia.
  rewrite Hlow, Hhigh, little_endian_bytes_append, Hlen.
  rewrite (Z.add_comm (little_endian_to_bv 8 high_bytes * 2 ^ (8 * first))).
  symmetry. apply Z_to_bv_small.
  change (Z.of_N (Z.to_N (8 * first))) with (Z.of_N (MachineWord.Z_idx (8 * first))).
  assert (Hbound := bv_unsigned_in_range _
    (bv_concat (Z.to_N (8 * width_bytes_Z w)) high low)).
  rewrite bv_concat_unsigned in Hbound.
  2: { unfold MachineWord.Z_idx. apply N2Z.inj.
       rewrite N2Z.inj_add, !Z2N.id by lia. lia. }
  rewrite lor_shift_add, Hlow, Hhigh in Hbound.
  unfold MachineWord.Z_idx in Hbound. rewrite Z2N.id in Hbound by lia.
  rewrite Z.add_comm. exact Hbound.
Qed.
