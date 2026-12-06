(** * Successful stores to translated scalar RAM ranges *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import StoreBuffer RamDrain.

Import ListNotations.
Open Scope Z_scope.

(** After protection succeeds, a single RAM range enqueues its complete
    prefix irrespective of the selected native access width. *)
Lemma scalar_ram_write_fragment_success attrs checks pa len bytes :
  pma_mem_type attrs = MainMemory ->
  scalar_write_range attrs checks [] pa len bytes []
    (None, sbuf_enqueue_bytes_aux pa (firstn len bytes)).
Proof.
  intro Hram. unfold scalar_write_range. rewrite Hram.
  split; reflexivity.
Qed.

Lemma scalar_ram_write_fragment_drains base size ram pa len bytes :
  base <= bv_unsigned pa ->
  bv_unsigned pa + Z.of_nat len <= base + size ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  let prefix := firstn len bytes in
  let buffer := sbuf_enqueue_bytes_aux pa prefix in
  bus_txns_step (ram_bus_step base size) (scalar_drain_txns buffer)
    ram (mem_write_bytes ram pa prefix).
Proof.
  intros Hlo Hhi Hwrap prefix buffer.
  change (bus_txns_step (ram_bus_step base size)
    (map drain_txn (sbuf_enqueue_bytes_aux pa prefix)) ram (mem_write_bytes ram pa prefix)).
  rewrite <- commit_enqueued_bytes.
  assert (Hprefix : (length prefix <= len)%nat).
  { unfold prefix. rewrite length_firstn. apply Nat.le_min_l. }
  apply commit_drains_in_ram, RamDrain.enqueued_bytes_in_range; lia.
Qed.

(** The same composition handles an interior range, whose drains precede
    the rest of the access, and a final range, whose buffer is retained. *)
Theorem scalar_ram_write_range_prepend translate cfg cs priv tlb
    va pa len tlb' attrs bytes rest walk tail result :
  translate cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  scalar_first_denied
    (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa len attrs) = None ->
  let buffer := sbuf_enqueue_bytes_aux pa (firstn len bytes) in
  let committed := scalar_commit_fragment rest buffer in
  scalar_write_ranges translate cfg cs priv (snd committed) tlb' rest
    (skipn len bytes) tail result ->
  scalar_write_ranges translate cfg cs priv [] tlb ((va, len) :: rest)
    bytes (walk ++ fst committed ++ tail) result.
Proof.
  intros Htrans Hpma Hram Hallowed buffer committed Hnext.
  change (scalar_write_ranges translate cfg cs priv [] tlb ((va, len) :: rest)
    bytes (walk ++ [] ++ fst committed ++ tail) result).
  eapply ScalarWriteRangesNext with (attrs := attrs) (sbuf' := buffer).
  - exact Htrans.
  - exact Hpma.
  - exact Hallowed.
  - now apply scalar_ram_write_fragment_success.
  - exact Hnext.
Qed.

Theorem scalar_ram_write_range_success base size translate cfg cs priv tlb
    (ram : RamState) va pa len tlb' attrs bytes walk :
  translate cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  scalar_first_denied
    (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa len attrs) = None ->
  base <= bv_unsigned pa ->
  bv_unsigned pa + Z.of_nat len <= base + size ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  let prefix := firstn len bytes in
  let buffer := sbuf_enqueue_bytes_aux pa prefix in
  scalar_write_ranges translate cfg cs priv [] tlb [(va, len)] bytes walk
    (StoreOk buffer tlb') /\
  bus_txns_step (ram_bus_step base size) (scalar_drain_txns buffer)
    ram (mem_write_bytes ram pa prefix).
Proof.
  intros Htrans Hpma Hram Hallowed Hlo Hhi Hwrap prefix buffer.
  split.
  - rewrite <- (app_nil_r walk).
    change (scalar_write_ranges translate cfg cs priv [] tlb [(va, len)] bytes
      (walk ++ fst (scalar_commit_fragment [] buffer) ++ []) (StoreOk buffer tlb')).
    eapply scalar_ram_write_range_prepend with (tail := []);
      [exact Htrans | exact Hpma | exact Hram | exact Hallowed | constructor].
  - exact (scalar_ram_write_fragment_drains base size ram pa len bytes Hlo Hhi Hwrap).
Qed.
