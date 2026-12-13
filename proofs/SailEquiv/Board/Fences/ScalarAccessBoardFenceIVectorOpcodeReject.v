From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailWordOps
  ScalarAccessBoardFenceIGeneratedPrefix.

Open Scope Z_scope.

Lemma scalar_fencei_vector_opcode_reject (raw : word32) :
  scalar_fencei_decode_fields raw ->
  @eq_vec 7 (@subrange_vec_dec 32 raw 6 0) (Z_to_bv 7 119) = false.
Proof.
  intros [Hopcode _].
  apply eq_vec_false_iff.
  rewrite (sail_low7 32).
  change (bv_extract 0 7 raw <> Z_to_bv 7 119).
  rewrite Hopcode.
  intro H.
  apply (f_equal bv_unsigned) in H.
  vm_compute in H.
  discriminate H.
Qed.
