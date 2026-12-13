(** * Reassembly of consecutive scalar read slices *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord TypeCasts Operators_mwords.
From RocqVMProofs.SailEquiv Require Import SailBridge Bitfield SailByteAssembly
  ScalarAccessReadLoop.

Open Scope Z_scope.

Definition scalar_read_piece count chunk (word : mword (8 * count * chunk))
    (index : Z) : mword (8 * chunk) :=
  @bv_extract (Z.to_N (8 * count * chunk)) (Z.to_N (8 * index * chunk))
    (Z.to_N (8 * chunk)) word.

Local Ltac scalar_read_concrete_updates bits piece_bits count word initial :=
  lazymatch count with
  | O => constr:(initial)
  | S ?previous =>
    let data := scalar_read_concrete_updates bits piece_bits previous word initial in
    let low := eval vm_compute in (piece_bits * Z.of_nat previous) in
    let high := eval vm_compute in (low + piece_bits - 1) in
    let offset := eval vm_compute in (Z.to_N low) in
    let width := eval vm_compute in (Z.to_N piece_bits) in
    constr:(@update_subrange_vec_dec bits data high low (bv_extract offset width word))
  end.

Local Ltac scalar_read_retain_low_fields total remaining high piece :=
  lazymatch remaining with
  | O => idtac
  | S ?rest =>
    let low := eval vm_compute in ((total - high)%N) in
    rewrite (extract_concat_low high low), extract_all by (vm_compute; congruence);
    let next := eval vm_compute in ((high + piece)%N) in
    scalar_read_retain_low_fields total rest next piece
  end.

Local Ltac scalar_read_join_fields remaining low piece :=
  lazymatch remaining with
  | O => idtac
  | S ?rest =>
    rewrite <- (extract_join piece low 0);
    let next := eval vm_compute in ((low + piece)%N) in
    scalar_read_join_fields rest next piece
  end.

Theorem scalar_read_accumulate_consecutive (more : nat) (chunk : Z)
    (initial word : mword (8 * Z.of_nat (S more) * chunk)) :
  1 <= chunk ->
  Z.of_nat (S more) * chunk <= 8 ->
  scalar_read_accumulate (Z.of_nat (S more)) chunk more
    (scalar_read_piece (Z.of_nat (S more)) chunk word) 0 initial = word.
Proof.
  intros Hchunk Hsize.
  assert (Hbound : chunk <= 8).
  { pose proof (Nat2Z.is_nonneg more). rewrite Nat2Z.inj_succ in Hsize. nia. }
  destruct more as [|[|[|[|[|[|[|[|more]]]]]]]].
  all: try solve [repeat rewrite Nat2Z.inj_succ in Hsize; pose proof (Nat2Z.is_nonneg more); nia].
  all: assert (Hcases : chunk = 1 \/ chunk = 2 \/ chunk = 3 \/ chunk = 4 \/
    chunk = 5 \/ chunk = 6 \/ chunk = 7 \/ chunk = 8) by lia.
  all: destruct Hcases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]].
  all: try solve [exfalso; cbv in Hsize; lia].
  all: lazymatch goal with
    | |- scalar_read_accumulate ?count ?chunk ?more _ _ ?initial = ?word =>
      let n := eval vm_compute in (S more) in
      let bits := eval vm_compute in (8 * count * chunk) in
      let piece_bits := eval vm_compute in (8 * chunk) in
      let total := eval vm_compute in (Z.to_N bits) in
      let piece := eval vm_compute in (Z.to_N piece_bits) in
      let updates := scalar_read_concrete_updates bits piece_bits n word initial in
      change (updates = word);
      unfold update_subrange_vec_dec;
      rewrite !autocast_refl; unfold to_word_idx;
      rewrite !MachineWord.cast_idx_refl;
      unfold MachineWord.update_slice, MachineWord.slice;
      rewrite SailByteAssembly.concat_zero_hi;
      scalar_read_retain_low_fields total more piece piece;
      rewrite SailByteAssembly.concat_zero_lo;
      scalar_read_join_fields more piece piece;
      first [reflexivity | apply extract_all]
    end.
Qed.

Corollary scalar_read_accumulate_zeros (more : nat) (chunk : Z)
    (word : mword (8 * Z.of_nat (S more) * chunk)) :
  1 <= chunk ->
  Z.of_nat (S more) * chunk <= 8 ->
  scalar_read_accumulate (Z.of_nat (S more)) chunk more
    (scalar_read_piece (Z.of_nat (S more)) chunk word) 0
    (Sail.zeros' (8 * Z.of_nat (S more) * chunk)) = word.
Proof. apply scalar_read_accumulate_consecutive. Qed.
