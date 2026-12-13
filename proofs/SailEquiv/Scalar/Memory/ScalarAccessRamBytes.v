(** * Normalized native-width reads for one Sail scalar RAM access *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailRun RamWriteAdapter SailPhysicalBus
  SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import RamChunks ScalarAccessSourceGeometry.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_advance_blocks (pa : paddr) (i n : nat) :
  advance pa (S i * n) = advance (advance pa (i * n)) n.
Proof.
  unfold advance. rewrite <- bv_add_Z_add_l.
  f_equal. change (Z.of_nat (n + i * n) = Z.of_nat (i * n) + Z.of_nat n).
  rewrite Nat2Z.inj_add. lia.
Qed.

Local Lemma scalar_uniform_partition (pa : paddr) (w : AccessWidth)
    (start count : nat) :
  let n := width_bytes w in
  access_partition (advance pa (start * n)) (count * n)
    (map (fun i => (advance pa (i * n), w)) (seq start count)).
Proof.
  cbv zeta.
  revert start. induction count as [|count IH]; intro start.
  - constructor.
  - cbn [Nat.mul seq map]. constructor.
    rewrite <- scalar_advance_blocks. apply IH.
Qed.

Local Lemma scalar_read_partition_ram (ram : RamState) (pa : paddr) len chunks :
  access_partition pa len chunks ->
  scalar_read_chunks [] (map (fun '(addr, w) => (addr, w, true)) chunks)
    (map (ram_read_txn ram RData) chunks)
    (inl (mem_read_bytes ram pa len)).
Proof.
  induction 1 as [pa|pa w n chunks Hparts IH].
  - constructor.
  - cbn [map ram_read_txn]. rewrite mem_read_bytes_append.
    pose proof (@ScalarReadNext [] pa w _
      (le_bytes_to_word64 (mem_read_bytes ram pa (width_bytes w))) _ _ IH) as Hread.
    cbn beta iota in Hread.
    rewrite RamChunks.overlay_empty, bytes_word_roundtrip in Hread
      by apply length_mem_read_bytes.
    exact Hread.
Qed.

Local Lemma scalar_uniform_ram_bus base size ram pa len chunks :
  access_partition pa len chunks ->
  base <= bv_unsigned pa ->
  bv_unsigned pa + Z.of_nat len <= base + size ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  bus_txns_step (ram_bus_step base size) (map (ram_read_txn ram RData) chunks) ram ram.
Proof.
  induction 1 as [pa|pa w n tail Hpartition IH]; intros Hlo Hhi Hwrap.
  - constructor.
  - rewrite Nat2Z.inj_add in Hhi, Hwrap.
    assert (Hnext : bv_unsigned (advance pa (width_bytes w)) =
        bv_unsigned pa + Z.of_nat (width_bytes w)).
    { unfold advance. rewrite bv_add_Z_unsigned, bv_wrap_small; [reflexivity |].
      pose proof (bv_unsigned_in_range 64 pa). lia. }
    cbn [map ram_read_txn]. econstructor.
    + apply Ram_Load. unfold range_contains, width_bytes_Z.
      apply bool_decide_true. lia.
    + apply IH; rewrite Hnext; lia.
Qed.

Theorem sail_scalar_ram_read_normalizes base size (cs : CsrState) (eff : PrivilegeMode)
    (ram : RamState) (pa : paddr) (len : nat) (attrs : PMAAttributes) :
  scalar_aligned_odd_range pa len = true ->
  pma_mem_type attrs = MainMemory ->
  pmp_check_loop (csr_pmp cs) eff (bv_unsigned pa) (Z.of_nat len) AccLoad all_pmp_indices = true ->
  base <= bv_unsigned pa ->
  bv_unsigned pa + Z.of_nat len <= base + size ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  exists txns,
    scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa len attrs) txns
      (inl (mem_read_bytes ram pa len)) /\
    flat_map data_read_bytes txns = addressed_bytes pa (mem_read_bytes ram pa len) /\
    bus_txns_step (ram_bus_step base size) txns ram ram.
Proof.
  intros Hodd Hram Hallowed Hlo Hhi Hwrap.
  set (w := scalar_uniform_width pa len).
  set (n := width_bytes w).
  set (count := (len / n)%nat).
  set (chunks := map (fun i => (advance pa (i * n), w)) (seq 0 count)).
  assert (Hpart : access_partition pa len chunks).
  { pose proof (scalar_uniform_partition pa w 0 count) as Hpart.
    cbv zeta in Hpart. fold n chunks in Hpart.
    assert (Hcover : (count * n = len)%nat) by apply scalar_uniform_width_covers.
    rewrite Hcover in Hpart.
    change (access_partition (advance pa 0) len chunks) in Hpart.
    unfold advance in Hpart. now rewrite bv_add_Z_0 in Hpart. }
  exists (map (ram_read_txn ram RData) chunks). split.
  - unfold scalar_physical_checks. rewrite Hodd, Hram, Hallowed.
    change (scalar_read_chunks [] (map (fun i => (advance pa (i * n), w, true)) (seq 0 count))
      (map (ram_read_txn ram RData) chunks) (inl (mem_read_bytes ram pa len))).
    pose proof (scalar_read_partition_ram ram pa len chunks Hpart) as Hread.
    unfold chunks at 1 in Hread. now rewrite map_map in Hread.
  - split.
    + now apply partition_read_bytes.
    + eapply scalar_uniform_ram_bus; eassumption.
Qed.

Theorem sail_and_hart_nonstandard_scalar_ram_read cfg s mem req cs eff len attrs :
  let pa := ram_address req in
  let bytes := mem_read_bytes (sail_main_ram mem) pa len in
  sail_nonstandard_scalar_read_bytes req = Some len ->
  sail_physical_byte_range (vb_ram_base cfg) (vb_ram_size cfg) pa len = true ->
  scalar_aligned_odd_range pa len = true ->
  pma_mem_type attrs = MainMemory ->
  pmp_check_loop (csr_pmp cs) eff (bv_unsigned pa) (Z.of_nat len) AccLoad all_pmp_indices = true ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  exists txns,
    scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa len attrs) txns
      (inl bytes) /\
    flat_map data_read_bytes txns = addressed_bytes pa bytes /\
    bus_txns_step (ram_bus_step (vb_ram_base cfg) (vb_ram_size cfg)) txns
      (sail_main_ram mem) (sail_main_ram mem) /\
    sail_scalar_physical_effects cfg _ (SI.MemRead req) (s, mem) =
      Some (inl (Z_to_bv _ (little_endian_to_bv 8 bytes), Z_to_bv _ 0), (s, mem)).
Proof.
  intros pa bytes Hreq Hrange Halign Hram Hpmp Hwrap.
  pose proof Hrange as Hbounds. unfold sail_physical_byte_range in Hbounds.
  apply bool_decide_eq_true_1 in Hbounds. destruct Hbounds as [Hlo Hhi].
  destruct (sail_scalar_ram_read_normalizes (vb_ram_base cfg) (vb_ram_size cfg)
    cs eff (sail_main_ram mem) pa len attrs Halign Hram Hpmp Hlo Hhi Hwrap)
    as (txns & Hread & Htrace & Hbus).
  exists txns. split; [exact Hread | split; [exact Htrace | split; [exact Hbus |]]].
  now apply sail_nonstandard_scalar_load_ram.
Qed.
