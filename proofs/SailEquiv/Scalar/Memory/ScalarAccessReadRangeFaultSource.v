(** * Source scalar loads read the permitted prefix before a PMP fault *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import RamChunks ScalarAccessWritePmpFault
  ScalarAccessReadRangeSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition read_chunk_of_check (check : paddr * AccessWidth * bool)
    : paddr * AccessWidth := (fst (fst check), snd (fst check)).

(** Turn an allowed prefix followed by a denied check into the source model's
    real RAM read transactions. The denied item and every later item generate
    no data transaction. *)
Lemma scalar_read_chunks_denied_after_prefix ram sbuf prefix fault width suffix :
  Forall (fun '(_, _, allowed) => allowed = true) prefix ->
  scalar_read_chunks sbuf
    (prefix ++ (fault, width, false) :: suffix)
    (map (fun check => ram_read_txn ram RData (read_chunk_of_check check)) prefix)
    (inr fault).
Proof.
  induction prefix as [|[[pa w] allowed] prefix IH]; intro Hall.
  - cbn. constructor.
  - inversion Hall as [|check rest Hhead Htail]; subst.
    cbn [List.app map read_chunk_of_check ram_read_txn].
    eapply ScalarReadNext with
      (result := inr fault)
      (value := le_bytes_to_word64 (mem_read_bytes ram pa (width_bytes w))).
    change (scalar_read_chunks sbuf (prefix ++ (fault, width, false) :: suffix)
      (map (fun check => ram_read_txn ram RData (read_chunk_of_check check)) prefix)
      (inr fault)).
    exact (IH Htail).
Qed.

(** Extract the concrete transaction prefix selected by [scalar_first_denied]. *)
Theorem scalar_read_chunks_first_pmp_denied ram sbuf checks fault :
  scalar_first_denied checks = Some fault ->
  exists prefix width suffix,
    checks = prefix ++ (fault, width, false) :: suffix /\
    Forall (fun '(_, _, allowed) => allowed = true) prefix /\
    scalar_read_chunks sbuf checks
      (map (fun check => ram_read_txn ram RData (read_chunk_of_check check)) prefix)
      (inr fault).
Proof.
  intros Hdenied.
  destruct (scalar_first_denied_prefix _ _ Hdenied)
    as (prefix & width & suffix & Hshape & Hall).
  exists prefix, width, suffix. repeat split; try assumption.
  rewrite Hshape. now apply scalar_read_chunks_denied_after_prefix.
Qed.

(** Pure RAM effect for a contiguous prefix partition. This adds the data-bus
    evidence to [scalar_read_chunks_first_pmp_denied] when its prefix is known
    to partition the beginning of the scalar range. *)
Lemma scalar_read_prefix_ram_effect base size ram pa len chunks :
  access_partition pa len chunks ->
  base <= bv_unsigned pa ->
  bv_unsigned pa + Z.of_nat len <= base + size ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  bus_txns_step (ram_bus_step base size)
    (map (ram_read_txn ram RData) chunks) ram ram /\
  flat_map data_read_bytes (map (ram_read_txn ram RData) chunks) =
    addressed_bytes pa (mem_read_bytes ram pa len).
Proof.
  induction 1 as [pa|pa w n rest Hpart IH]; intros Hlo Hhi Hwrap.
  - split; [constructor|reflexivity].
  - rewrite Nat2Z.inj_add in Hhi, Hwrap.
    assert (Hnext : bv_unsigned (advance pa (width_bytes w)) =
      bv_unsigned pa + Z.of_nat (width_bytes w)).
    { unfold advance. rewrite bv_add_Z_unsigned, bv_wrap_small; [reflexivity|].
      pose proof (bv_unsigned_in_range 64 pa). lia. }
    destruct (IH ltac:(rewrite Hnext; lia)
      ltac:(rewrite Hnext; lia) ltac:(rewrite Hnext; lia))
      as [Hbus Hbytes].
    split.
    + cbn [map ram_read_txn]. econstructor.
      * apply Ram_Load. unfold range_contains, width_bytes_Z.
        apply bool_decide_true. lia.
      * exact Hbus.
    + apply partition_read_bytes. constructor. exact Hpart.
Qed.

(** MainMemory source range fault: the read relation stops at the first
    denied PMP check, while the bus has performed only the permitted prefix. *)
Theorem scalar_ram_read_first_pmp_denied_source base size cs eff sbuf ram pa len attrs fault
    prefix width suffix prefix_len :
  pma_mem_type attrs = MainMemory ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len attrs) = Some fault ->
  scalar_physical_checks cs eff AccLoad pa len attrs =
    prefix ++ (fault, width, false) :: suffix ->
  Forall (fun '(_, _, allowed) => allowed = true) prefix ->
  access_partition pa prefix_len (map read_chunk_of_check prefix) ->
  base <= bv_unsigned pa ->
  bv_unsigned pa + Z.of_nat prefix_len <= base + size ->
  bv_unsigned pa + Z.of_nat prefix_len < bv_modulus 64 ->
  let txns := map (fun check => ram_read_txn ram RData (read_chunk_of_check check)) prefix in
  scalar_read_chunks sbuf (scalar_physical_checks cs eff AccLoad pa len attrs) txns
    (inr fault) /\
  bus_txns_step (ram_bus_step base size) txns ram ram /\
  flat_map data_read_bytes txns = addressed_bytes pa (mem_read_bytes ram pa prefix_len).
Proof.
  intros Hmain Hdenied Hshape Hall Hpartition Hlo Hhi Hwrap txns.
  assert (Hchunks : scalar_read_chunks sbuf
    (prefix ++ (fault, width, false) :: suffix) txns (inr fault)).
  { unfold txns. now apply scalar_read_chunks_denied_after_prefix. }
  assert (Hram : bus_txns_step (ram_bus_step base size) txns ram ram /\
    flat_map data_read_bytes txns = addressed_bytes pa (mem_read_bytes ram pa prefix_len)).
  { unfold txns. rewrite <- map_map. apply scalar_read_prefix_ram_effect; assumption. }
  rewrite Hshape. destruct Hram as [Hbus Hbytes]. now split.
Qed.

(** Feed the same prefix transactions into the virtual-range source relation.
    The access-fault result follows the first denied physical address through
    [scalar_fault_address], and the bus frame shows that only earlier chunks
    were read. *)
Theorem scalar_ram_read_range_first_pmp_denied_source translate cfg cs priv tlb tlb'
    sbuf va pa len rest ts1 attrs fault prefix width suffix prefix_len base size ram :
  translate cfg cs tlb priv AccLoad va ts1 (TransOk pa tlb') ->
  pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  scalar_first_denied
    (scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa len attrs) =
      Some fault ->
  scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa len attrs =
    prefix ++ (fault, width, false) :: suffix ->
  Forall (fun '(_, _, allowed) => allowed = true) prefix ->
  access_partition pa prefix_len (map read_chunk_of_check prefix) ->
  base <= bv_unsigned pa ->
  bv_unsigned pa + Z.of_nat prefix_len <= base + size ->
  bv_unsigned pa + Z.of_nat prefix_len < bv_modulus 64 ->
  exists reads,
    scalar_read_ranges translate cfg cs priv sbuf tlb ((va, len) :: rest)
      (ts1 ++ reads)
      (LoadFault ExcLoadAccessFault (scalar_fault_address va pa fault) tlb') /\
    bus_txns_step (ram_bus_step base size) reads ram ram /\
    flat_map data_read_bytes reads =
      addressed_bytes pa (mem_read_bytes ram pa prefix_len).
Proof.
  intros Htrans Hpma Hmain Hdenied Hshape Hall Hpartition Hlo Hhi Hwrap.
  destruct (scalar_ram_read_first_pmp_denied_source base size cs
    (effective_priv cs priv AccLoad) sbuf ram pa len attrs fault prefix width suffix prefix_len
    Hmain Hdenied Hshape Hall Hpartition Hlo Hhi Hwrap) as [Hchunks [Hbus Hbytes]].
  exists (map (fun check => ram_read_txn ram RData (read_chunk_of_check check)) prefix).
  split.
  - eapply ScalarReadRangesAccessFault with (attrs := attrs) (fault := fault)
      (ts1 := ts1) (ts2 :=
        map (fun check => ram_read_txn ram RData (read_chunk_of_check check)) prefix).
    + exact Htrans.
    + exact Hpma.
    + now left.
    + exact Hchunks.
  - now split.
Qed.
