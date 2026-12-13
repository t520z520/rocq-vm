(** * Generated serialization of scalar chunks into Sail write requests *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailByteAssembly Bitfield MemComposition.

Open Scope Z_scope.

Local Ltac scalar_write_fields count word :=
  lazymatch count with
  | O => fail
  | S O => constr:(bv_extract 0 8 word)
  | S ?previous =>
    let lower := scalar_write_fields previous word in
    let low := eval vm_compute in (8 * N.of_nat previous)%N in
    let width := eval vm_compute in (low + 8)%N in
    constr:(bv_concat width (bv_extract low 8 word) lower)
  end.

Local Ltac scalar_join_write_fields remaining low :=
  lazymatch remaining with
  | O => idtac
  | S ?rest =>
    rewrite <- (extract_join 8 low 0);
    let next := eval vm_compute in ((low + 8)%N) in
    scalar_join_write_fields rest next
  end.

Lemma sail_to_bytes_le_scalar_count bytes (data : mword (8 * Z.of_nat bytes)) :
  (1 <= bytes <= 8)%nat ->
  bv_unsigned (ST.Defs.bv_of_bytes (Sail.to_bytes_le (Z.of_nat bytes) data)) =
  bv_unsigned data.
Proof.
  intro Hbytes.
  destruct bytes as [|[|[|[|[|[|[|[|[|bytes]]]]]]]]]; try lia.
  1: apply (sail_to_bytes_le_bv_of_bytes W1).
  1: apply (sail_to_bytes_le_bv_of_bytes W2).
  2: apply (sail_to_bytes_le_bv_of_bytes W4).
  5: apply (sail_to_bytes_le_bv_of_bytes W8).
  all: lazymatch goal with
    | |- bv_unsigned (ST.Defs.bv_of_bytes (Sail.to_bytes_le (Z.of_nat ?n) ?word)) = _ =>
      let remaining := eval vm_compute in (Nat.pred n) in
      unfold ST.Defs.bv_of_bytes, Sail.to_bytes_le, foreach_Z_up;
      simpl; rewrite !autocast_refl;
      repeat rewrite SailByteAssembly.concat_zero_lo;
      cbn [Z.add Z.mul N.of_nat Nat.add];
      apply (proj1 (bv_eq _ _ _));
      let fields := scalar_write_fields n word in
      change (fields = word);
      scalar_join_write_fields remaining 8%N;
      apply extract_all
    end.
Qed.
