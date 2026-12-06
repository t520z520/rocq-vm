(** * Successful physical reads of a translated scalar RAM range *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import RamChunks ScalarAccessSourceGeometry
  ScalarAccessRamBytes.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_no_denied_flags (checks : list (paddr * AccessWidth * bool)) :
  scalar_first_denied checks = None ->
  map (fun '(addr, width, _) => (addr, width, true)) checks = checks.
Proof.
  induction checks as [|[[addr width] allowed] checks IH].
  - reflexivity.
  - destruct allowed; cbn [map scalar_first_denied]; intro Hnone.
    + now rewrite (IH Hnone).
    + discriminate.
Qed.

Theorem scalar_ram_read_chunks_success base size (cs : CsrState) (eff : PrivilegeMode)
    (ram : RamState) (pa : paddr) (len : nat) (attrs : PMAAttributes) :
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len attrs) = None ->
  base <= bv_unsigned pa ->
  bv_unsigned pa + Z.of_nat len <= base + size ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  exists reads,
    scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa len attrs) reads
      (inl (mem_read_bytes ram pa len)) /\
    flat_map data_read_bytes reads = addressed_bytes pa (mem_read_bytes ram pa len) /\
    bus_txns_step (ram_bus_step base size) reads ram ram.
Proof.
  intros Hallowed Hlo Hhi Hwrap.
  set (w := scalar_uniform_width pa len).
  set (n := width_bytes w).
  set (count := (len / n)%nat).
  set (chunks := map (fun i => (advance pa (i * n), w)) (seq 0 count)).
  assert (Hpartition : access_partition pa len chunks).
  { pose proof (ScalarAccessRamBytes.scalar_uniform_partition pa w 0 count) as Hpart.
    cbv zeta in Hpart. fold n chunks in Hpart.
    assert (Hcover : (count * n = len)%nat) by apply scalar_uniform_width_covers.
    rewrite Hcover in Hpart.
    change (access_partition (advance pa 0) len chunks) in Hpart.
    unfold advance in Hpart. now rewrite bv_add_Z_0 in Hpart. }
  assert (Hchecks : scalar_physical_checks cs eff AccLoad pa len attrs =
    map (fun '(addr, width) => (addr, width, true)) chunks).
  { rewrite <- (scalar_no_denied_flags _ Hallowed) at 1.
    unfold scalar_physical_checks, chunks.
    rewrite !map_map. reflexivity. }
  exists (map (ram_read_txn ram RData) chunks).
  split.
  - rewrite Hchecks. now apply ScalarAccessRamBytes.scalar_read_partition_ram.
  - split.
    + now apply partition_read_bytes.
    + eapply ScalarAccessRamBytes.scalar_uniform_ram_bus; eassumption.
Qed.

(** The first translation trace precedes the RAM read transactions, and
    the remaining ranges begin at the updated TLB. A fault in the
    remaining ranges is propagated after the first range has been read. *)
Theorem scalar_ram_read_range_prepend base size translate cfg cs priv tlb
    (ram : RamState) va pa len tlb' attrs walk rest tail result :
  translate cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  scalar_first_denied
    (scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa len attrs) = None ->
  base <= bv_unsigned pa ->
  bv_unsigned pa + Z.of_nat len <= base + size ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  scalar_read_ranges translate cfg cs priv [] tlb' rest tail result ->
  exists reads,
    scalar_read_ranges translate cfg cs priv [] tlb ((va, len) :: rest)
      (walk ++ reads ++ tail)
      (match result with
       | LoadOk later tlb'' => LoadOk (mem_read_bytes ram pa len ++ later) tlb''
       | LoadFault exc fault tlb'' => LoadFault exc fault tlb''
       end) /\
    flat_map data_read_bytes reads = addressed_bytes pa (mem_read_bytes ram pa len) /\
    bus_txns_step (ram_bus_step base size) reads ram ram.
Proof.
  intros Htrans Hpma Hram Hallowed Hlo Hhi Hwrap Hrest.
  destruct (scalar_ram_read_chunks_success base size cs (effective_priv cs priv AccLoad)
    ram pa len attrs Hallowed Hlo Hhi Hwrap) as (reads & Hread & Htrace & Hbus).
  exists reads. split; [|now split].
  eapply ScalarReadRangesNext with (attrs := attrs) (result := result).
  - exact Htrans.
  - exact Hpma.
  - now left.
  - exact Hread.
  - exact Hrest.
Qed.

Theorem scalar_ram_read_range_success base size translate cfg cs priv tlb
    (ram : RamState) va pa len tlb' attrs walk :
  translate cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  scalar_first_denied
    (scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa len attrs) = None ->
  base <= bv_unsigned pa ->
  bv_unsigned pa + Z.of_nat len <= base + size ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  exists reads,
    scalar_read_ranges translate cfg cs priv [] tlb [(va, len)] (walk ++ reads)
      (LoadOk (mem_read_bytes ram pa len) tlb') /\
    flat_map data_read_bytes reads = addressed_bytes pa (mem_read_bytes ram pa len) /\
    bus_txns_step (ram_bus_step base size) reads ram ram.
Proof.
  intros Htrans Hpma Hram Hallowed Hlo Hhi Hwrap.
  assert (Hdone : scalar_read_ranges translate cfg cs priv [] tlb' [] [] (LoadOk [] tlb'))
    by constructor.
  destruct (scalar_ram_read_range_prepend base size translate cfg cs priv tlb ram
    va pa len tlb' attrs walk [] [] (LoadOk [] tlb')
    Htrans Hpma Hram Hallowed Hlo Hhi Hwrap Hdone) as (reads & Hread & Htrace & Hbus).
  exists reads. cbn beta iota in Hread. rewrite !app_nil_r in Hread.
  now split; [exact Hread | split].
Qed.
