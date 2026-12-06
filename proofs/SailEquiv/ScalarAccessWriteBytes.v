(** * Consecutive scalar store payloads and RAM write composition *)
From Stdlib Require Import List ZArith Lia Ring.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Values MachineWord TypeCasts Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVMProofs.SailEquiv Require Import RamChunks ScalarAccessReadBytes.

Import ListNotations.
Open Scope Z_scope.

(** The generated loop selects this slice before its physical write. *)
Lemma scalar_write_subrange_extract width chunk offset (data : mword (8 * width)) :
  0 < chunk ->
  (autocast (subrange_vec_dec data
    (8 * (offset + 1) * chunk - 1) (8 * offset * chunk)) : mword (8 * chunk)) =
  @bv_extract (Z.to_N (8 * width)) (Z.to_N (8 * offset * chunk)) (Z.to_N (8 * chunk)) data.
Proof.
  intro Hchunk. unfold subrange_vec_dec.
  replace (8 * (offset + 1) * chunk - 1 - 8 * offset * chunk + 1) with (8 * chunk)
    by ring.
  rewrite autocast_refl.
  symmetry. apply to_word_idx_cast. lia.
Qed.

Definition scalar_store_payload_bytes (len : nat)
    (data : bv (8 * N.of_nat len)) : list byte :=
  bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned data).

Lemma scalar_store_payload_bytes_length len data :
  length (scalar_store_payload_bytes len data) = len.
Proof.
  unfold scalar_store_payload_bytes.
  change (@length (bv 8) (bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned data)) = len).
  rewrite length_bv_to_little_endian by lia. apply Nat2Z.id.
Qed.

Theorem scalar_store_extract_byte_slice (prefix bytes suffix : nat)
    (data : bv (8 * N.of_nat (prefix + bytes + suffix))) :
  bv_to_little_endian (Z.of_nat bytes) 8
    (bv_unsigned (bv_extract (8 * N.of_nat prefix) (8 * N.of_nat bytes) data)) =
  firstn bytes (skipn prefix (scalar_store_payload_bytes (prefix + bytes + suffix) data)).
Proof.
  set (payload := scalar_store_payload_bytes (prefix + bytes + suffix) data).
  set (low := firstn prefix payload).
  set (piece := firstn bytes (skipn prefix payload)).
  set (high := skipn bytes (skipn prefix payload)).
  assert (Hlen : length payload = (prefix + bytes + suffix)%nat)
    by apply scalar_store_payload_bytes_length.
  assert (Hlow : length low = prefix).
  { unfold low. rewrite length_firstn, Hlen. lia. }
  assert (Hpiece : length piece = bytes).
  { unfold piece. rewrite length_firstn, length_skipn, Hlen. lia. }
  assert (Hsplit : low ++ piece ++ high = payload).
  { unfold low, piece, high. now rewrite !firstn_skipn. }
  assert (Hpacked : Z_to_bv (8 * N.of_nat (prefix + bytes + suffix))
    (little_endian_to_bv 8 payload) = data).
  { unfold payload, scalar_store_payload_bytes.
    apply Z_to_bv_little_endian_to_bv_to_little_endian; [lia |].
    rewrite <- Z_nat_N, Nat2Z.id. apply N.mul_comm. }
  pose proof (scalar_read_extract_byte_slice low piece high) as Hslice.
  cbv zeta in Hslice. rewrite Hlow, Hpiece, Hsplit, Hlen, Hpacked in Hslice.
  change (bv_to_little_endian (Z.of_nat bytes) 8
    (bv_unsigned (bv_extract (8 * N.of_nat prefix) (8 * N.of_nat bytes) data)) = piece).
  change (@length (bv 8) piece = bytes) in Hpiece.
  rewrite Hslice. rewrite Z_to_bv_small.
  - apply bv_to_little_endian_to_bv. now rewrite Hpiece.
  - unfold bv_modulus. rewrite N2Z.inj_mul, nat_N_Z, <- Hpiece.
    change (Z.of_N 8) with 8. rewrite Z.mul_comm.
    apply little_endian_to_bv_bound.
Qed.

Lemma scalar_mem_write_bytes_append ram pa (prefix suffix : list byte) :
  mem_write_bytes ram pa (prefix ++ suffix) =
  mem_write_bytes (mem_write_bytes ram pa prefix) (advance pa (length prefix)) suffix.
Proof.
  revert ram pa. induction prefix as [|b prefix IH]; intros ram pa.
  - cbn [app mem_write_bytes length]. now rewrite RamChunks.advance_zero.
  - cbn [app mem_write_bytes length]. now rewrite IH, RamChunks.advance_succ.
Qed.

Theorem scalar_store_commit_byte_slice ram pa (prefix bytes suffix : nat)
    (data : bv (8 * N.of_nat (prefix + bytes + suffix))) :
  let payload := scalar_store_payload_bytes (prefix + bytes + suffix) data in
  mem_write_bytes
    (mem_write_bytes ram pa (firstn prefix payload))
    (advance pa prefix)
    (bv_to_little_endian (Z.of_nat bytes) 8
      (bv_unsigned (bv_extract (8 * N.of_nat prefix) (8 * N.of_nat bytes) data))) =
  mem_write_bytes ram pa (firstn (prefix + bytes) payload).
Proof.
  intro payload.
  assert (Hlow : length (firstn prefix payload) = prefix).
  { unfold payload. rewrite length_firstn, scalar_store_payload_bytes_length. lia. }
  rewrite scalar_store_extract_byte_slice. fold payload.
  replace (advance pa prefix) with (advance pa (length (firstn prefix payload)))
    by (now rewrite Hlow).
  rewrite <- scalar_mem_write_bytes_append.
  f_equal.
  pose proof (firstn_app_2 bytes (firstn prefix payload) (skipn prefix payload)) as Happend.
  rewrite Hlow, firstn_skipn in Happend.
  symmetry. exact Happend.
Qed.
