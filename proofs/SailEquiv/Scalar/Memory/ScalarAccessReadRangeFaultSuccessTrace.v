(** * Successful bus transactions before the first scalar LOAD PMP denial *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVMProofs.SailEquiv Require Import RamChunks ScalarAccessReadRangeFaultPartition
  ScalarAccessReadRangeFaultSource ScalarAccessSourceRamTrace.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_ram_read_first_denied_prefix_success
    cs eff sbuf pa len attrs fault base size ram :
  (1 <= len <= 8)%nat ->
  pma_mem_type attrs = MainMemory ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len attrs) = Some fault ->
  base <= bv_unsigned pa ->
  bv_unsigned pa + Z.of_nat len <= base + size ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  exists reads prefix_len,
    scalar_read_chunks sbuf
      (scalar_physical_checks cs eff AccLoad pa len attrs) reads (inr fault) /\
    bus_txns_step (ram_bus_step base size) reads ram ram /\
    Forall scalar_ram_load_store_success reads /\
    flat_map data_read_bytes reads = addressed_bytes pa (mem_read_bytes ram pa prefix_len) /\
    (prefix_len <= len)%nat.
Proof.
  intros Hlen Hmain Hdenied Hlo Hhi Hwrap.
  destruct (scalar_read_first_denied_prefix_has_partition cs eff pa len attrs fault
    Hlen Hmain Hdenied)
    as (prefix & chunk & suffix & prefix_len & Hshape & Hall & Hpartition & Hprefix_len).
  set (proj_access := ScalarAccessReadRangeFaultPartition.read_access_of_check).
  set (reads := map (fun check => ram_read_txn ram RData (proj_access check)) prefix).
  assert (Hchunks : scalar_read_chunks sbuf
    (scalar_physical_checks cs eff AccLoad pa len attrs) reads (inr fault)).
  { unfold reads, proj_access. rewrite Hshape. now apply scalar_read_chunks_denied_after_prefix. }
  destruct (scalar_read_prefix_ram_effect base size ram pa prefix_len
    (map proj_access prefix) Hpartition Hlo ltac:(lia) ltac:(lia))
    as [Hbus Hbytes].
  rewrite map_map in Hbus, Hbytes. fold reads in Hbus, Hbytes.
  exists reads, prefix_len. split; [exact Hchunks|]. split; [exact Hbus|]. split.
  - unfold reads. apply Forall_map, Forall_forall. intros check _.
    apply scalar_ram_read_txn_success.
  - now split.
Qed.
