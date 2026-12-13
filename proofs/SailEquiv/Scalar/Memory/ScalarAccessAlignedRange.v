(** * Adapt aligned scalar range checks to legacy single-chunk source steps *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart PMP Sv39.
From RocqVMProofs.SailEquiv Require Import ScalarAccessAlignedSource
  ScalarAccessSourceGeometry ScalarAccessRamBytes RamChunks StoreBuffer.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_aligned_width_is_uniform pa w :
  is_aligned pa w = true -> scalar_uniform_width pa (width_bytes w) = w.
Proof.
  intro Haligned.
  assert (Hmod : (bv_unsigned pa mod width_bytes_Z w =? 0) = true).
  { unfold is_aligned in Haligned. apply bool_decide_eq_true_1 in Haligned.
    now apply Z.eqb_eq. }
  destruct w; unfold width_bytes_Z in Hmod; cbn [width_bytes] in Hmod;
    unfold scalar_uniform_width; cbn [width_bytes].
  - change ((bv_unsigned pa mod 1 =? 0) = true) in Hmod.
    replace (Z.of_nat 1 mod 8 =? 0)%Z with false by reflexivity.
    replace (Z.of_nat 1 mod 4 =? 0)%Z with false by reflexivity.
    replace (Z.of_nat 1 mod 2 =? 0)%Z with false by reflexivity.
    rewrite !andb_false_r. reflexivity.
  - change ((bv_unsigned pa mod 2 =? 0) = true) in Hmod.
    replace (Z.of_nat 2 mod 8 =? 0)%Z with false by reflexivity.
    replace (Z.of_nat 2 mod 4 =? 0)%Z with false by reflexivity.
    replace (Z.of_nat 2 mod 2 =? 0)%Z with true by reflexivity.
    rewrite !andb_false_r. now rewrite Hmod.
  - change ((bv_unsigned pa mod 4 =? 0) = true) in Hmod.
    replace (Z.of_nat 4 mod 8 =? 0)%Z with false by reflexivity.
    replace (Z.of_nat 4 mod 4 =? 0)%Z with true by reflexivity.
    rewrite !andb_false_r. now rewrite Hmod.
  - change ((bv_unsigned pa mod 8 =? 0) = true) in Hmod.
    replace (Z.of_nat 8 mod 8 =? 0)%Z with true by reflexivity.
    now rewrite Hmod.
Qed.

Local Lemma scalar_aligned_checks_are_single cs eff acc pa w attrs :
  is_aligned pa w = true ->
  scalar_physical_checks cs eff acc pa (width_bytes w) attrs =
    [(pa, w, pmp_check (csr_pmp cs) eff pa w acc)].
Proof.
  intro Haligned.
  pose proof (scalar_aligned_width_is_uniform pa w Haligned) as Hwidth.
  assert (Hodd : scalar_aligned_odd_range pa (width_bytes w) = false).
  { destruct w; unfold scalar_aligned_odd_range; cbn [width_bytes];
      rewrite ?andb_false_r; reflexivity. }
  unfold scalar_physical_checks. rewrite Hwidth, Hodd.
  destruct w; cbn [width_bytes].
  all: rewrite Nat.div_same by lia.
  all: cbn [seq map].
  all: rewrite ?bv_add_Z_0; reflexivity.
Qed.

Theorem scalar_aligned_range_checks_to_single_access cfg cs eff acc pa w attrs :
  is_aligned pa w = true ->
  pma_check_range cfg pa (width_bytes_Z w) acc false false = Some attrs ->
  scalar_first_denied
    (scalar_physical_checks cs eff acc pa (width_bytes w) attrs) = None ->
  pma_check_access cfg pa w acc false false = Some attrs /\
  pmp_check (csr_pmp cs) eff pa w acc = true.
Proof.
  intros Haligned Hpma Hallowed. split.
  - unfold pma_check_access. exact Hpma.
  - rewrite scalar_aligned_checks_are_single in Hallowed by exact Haligned.
    cbn [scalar_first_denied] in Hallowed.
    destruct (pmp_check (csr_pmp cs) eff pa w acc); [reflexivity|discriminate].
Qed.

(** A successful aligned MainMemory range can now be consumed by the legacy
    single-fragment relation used by instruction macro proofs. *)
Theorem load_scalar_aligned_range_ram_source translate cfg cs priv tlb va pa w tlb'
    (walk : list BusTxn) (ram : RamState) base size attrs :
  is_aligned va w = true ->
  is_aligned pa w = true ->
  translate cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  pma_check_range cfg pa (width_bytes_Z w) AccLoad false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  scalar_first_denied
    (scalar_physical_checks cs (effective_priv cs priv AccLoad)
      AccLoad pa (width_bytes w) attrs) = None ->
  range_contains base size pa w = true ->
  let txn := ram_read_txn ram RData (pa, w) in
  load_scalar_using translate cfg cs priv [] tlb va w (walk ++ [txn])
    (LoadOk (mem_read_bytes ram pa (width_bytes w)) tlb') /\
  bus_txns_step (ram_bus_step base size) [txn] ram ram.
Proof.
  intros Hva Hpa Htrans Hpma Hram Hallowed Hrange txn.
  destruct (scalar_aligned_range_checks_to_single_access cfg cs
    (effective_priv cs priv AccLoad) AccLoad pa w attrs Hpa Hpma Hallowed)
    as [Hpma_access Hpmp].
  eapply load_scalar_aligned_ram_source; eassumption.
Qed.

(** The store form additionally exposes the real bytewise RAM drain. Its
    queued bytes are the ordinary little-endian scalar payload. *)
Theorem store_scalar_aligned_range_ram_effect translate cfg cs priv tlb va pa w tlb'
    (walk : list BusTxn) (ram : RamState) base size attrs (source : word64) :
  is_aligned va w = true ->
  is_aligned pa w = true ->
  translate cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  pma_check_range cfg pa (width_bytes_Z w) AccStore false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  scalar_first_denied
    (scalar_physical_checks cs (effective_priv cs priv AccStore)
      AccStore pa (width_bytes w) attrs) = None ->
  range_contains base size pa w = true ->
  bv_unsigned pa + width_bytes_Z w < bv_modulus 64 ->
  let bytes := word_to_le_bytes w source in
  let buffer := sbuf_enqueue_bytes [] pa bytes in
  store_scalar_using translate cfg cs priv [] tlb va w bytes walk
    (StoreOk buffer tlb') /\
  bus_txns_step (ram_bus_step base size) (map drain_txn buffer) ram
    (mem_write_bytes ram pa bytes).
Proof.
  intros Hva Hpa Htrans Hpma Hram Hallowed Hrange Hnowrap bytes buffer.
  destruct (scalar_aligned_range_checks_to_single_access cfg cs
    (effective_priv cs priv AccStore) AccStore pa w attrs Hpa Hpma Hallowed)
    as [Hpma_access Hpmp].
  unfold bytes, buffer.
  eapply store_scalar_aligned_ram_effect; eassumption.
Qed.
