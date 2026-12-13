(** * Determinism of all direct source scalar read-range outcomes *)
From Stdlib Require Import List ZArith Program.Equality.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceTranslationDeterminism
  ScalarAccessSourceFetchReadPrefix ScalarAccessSourceReadRangesOutcomeDeterminism
  ScalarAccessSourceReadRangesReadOnly.

Import ListNotations.
Open Scope Z_scope.

(** A generated AccessFault range cannot be confused with its successful-chunk
    continuation, even when the tail of that continuation faults at the same
    virtual address: the physical chunk result is part of the RAM-served trace. *)
Lemma scalar_read_chunks_ram_fault_success_exclusive base size sbuf checks
    fault bytes reads_fault reads_success ram :
  scalar_read_chunks sbuf checks reads_fault (inr fault) ->
  scalar_read_chunks sbuf checks reads_success (inl bytes) ->
  bus_txns_step (ram_bus_step base size) reads_fault ram ram ->
  bus_txns_step (ram_bus_step base size) reads_success ram ram -> False.
Proof.
  intros Hfault Hsuccess Hbus_fault Hbus_success.
  destruct (scalar_read_chunks_ram_result_deterministic base size sbuf checks
    reads_fault reads_success (inr fault) (inl bytes) ram
    Hfault Hsuccess Hbus_fault Hbus_success) as (_ & Hresult).
  discriminate Hresult.
Qed.

(** The only same-exception ambiguity at a nonempty head range is excluded by
    the exact served chunk outcome: one route faults in its chunks, while the
    other continues after successful chunks. *)
Lemma scalar_read_ranges_accessfault_next_ram_exclusive
    base size ram cfg cs priv sbuf tlb va len rest
    walk_fault pa_fault tlb_fault attrs_fault chunks_fault fault
    walk_next pa_next tlb_next attrs_next chunks_next bytes tail result :
  translate_addr_direct cfg cs tlb priv AccLoad va walk_fault
    (TransOk pa_fault tlb_fault) ->
  pma_check_range cfg pa_fault (Z.of_nat len) AccLoad false false = Some attrs_fault ->
  (pma_mem_type attrs_fault = MainMemory \/ sbuf = []) ->
  scalar_read_chunks sbuf
    (scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa_fault len attrs_fault)
    chunks_fault (inr fault) ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_next
    (TransOk pa_next tlb_next) ->
  pma_check_range cfg pa_next (Z.of_nat len) AccLoad false false = Some attrs_next ->
  (pma_mem_type attrs_next = MainMemory \/ sbuf = []) ->
  scalar_read_chunks sbuf
    (scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa_next len attrs_next)
    chunks_next (inl bytes) ->
  scalar_read_ranges translate_addr_direct cfg cs priv sbuf tlb_next rest tail result ->
  bus_txns_step (ram_bus_step base size) (walk_fault ++ chunks_fault) ram ram ->
  bus_txns_step (ram_bus_step base size) (walk_next ++ chunks_next ++ tail) ram ram ->
  False.
Proof.
  intros Hwalk_fault Hpma_fault Hmode_fault Hchunks_fault
    Hwalk_next Hpma_next Hmode_next Hchunks_next Htail Hbus_fault Hbus_next.
  pose proof (scalar_source_translation_only_loads cfg cs tlb priv AccLoad va
    walk_fault (TransOk pa_fault tlb_fault) Hwalk_fault) as Hwalk_fault_loads.
  pose proof (scalar_source_translation_only_loads cfg cs tlb priv AccLoad va
    walk_next (TransOk pa_next tlb_next) Hwalk_next) as Hwalk_next_loads.
  pose proof (scalar_read_chunks_trace_loads sbuf
    (scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa_fault len attrs_fault)
    chunks_fault (inr fault) Hchunks_fault) as Hchunks_fault_loads.
  pose proof (scalar_read_chunks_trace_loads sbuf
    (scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa_next len attrs_next)
    chunks_next (inl bytes) Hchunks_next) as Hchunks_next_loads.
  pose proof (scalar_read_ranges_direct_trace_loads cfg cs priv sbuf tlb_next rest tail result
    Htail) as Htail_loads.
  destruct (scalar_ram_read_prefix base size walk_fault chunks_fault ram ram
    Hwalk_fault_loads Hbus_fault) as (Hwalk_fault_bus & Hchunks_fault_bus).
  destruct (scalar_ram_read_prefix base size walk_next (chunks_next ++ tail) ram ram
    Hwalk_next_loads Hbus_next) as (Hwalk_next_bus & Hrest_next_bus).
  destruct (scalar_ram_read_prefix base size chunks_next tail ram ram
    Hchunks_next_loads Hrest_next_bus) as (Hchunks_next_bus & Htail_bus).
  destruct (scalar_source_direct_translation_ram_deterministic base size ram cfg cs tlb priv
    AccLoad va walk_fault (TransOk pa_fault tlb_fault)
    walk_next (TransOk pa_next tlb_next)
    Hwalk_fault Hwalk_next Hwalk_fault_bus Hwalk_next_bus)
    as (Hwalk_eq & Htrans_eq).
  inversion Htrans_eq; subst pa_next tlb_next.
  assert (Hattrs : attrs_fault = attrs_next) by congruence.
  subst attrs_next.
  destruct (scalar_read_chunks_ram_result_deterministic base size sbuf
    (scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa_fault len attrs_fault)
    chunks_fault chunks_next (inr fault) (inl bytes) ram
    Hchunks_fault Hchunks_next Hchunks_fault_bus Hchunks_next_bus) as (_ & Hresult).
  discriminate Hresult.
Qed.

(** Every nonempty source read plan begins with exactly one direct translation
    whose trace is a prefix of the served transaction sequence. *)
Lemma scalar_direct_read_ranges_first_translation_view cfg cs priv sbuf tlb va len rest reads result :
  scalar_read_ranges translate_addr_direct cfg cs priv sbuf tlb ((va, len) :: rest) reads result ->
  exists walk suffix trans_result,
    translate_addr_direct cfg cs tlb priv AccLoad va walk trans_result /\
    reads = walk ++ suffix.
Proof.
  intro Hread. inversion Hread; subst; try discriminate.
  all: eexists; eexists; eexists; split; [eassumption|first [reflexivity|now rewrite app_nil_r]].
Qed.

(** The first translation is common to both served derivations, regardless of
    whether the range ends in a walk fault, PMA fault, chunk fault, or tail. *)
Lemma scalar_direct_read_ranges_first_translation_ram_deterministic
    base size ram cfg cs priv sbuf tlb va len rest
    reads1 reads2 result1 result2 :
  scalar_read_ranges translate_addr_direct cfg cs priv sbuf tlb ((va, len) :: rest) reads1 result1 ->
  scalar_read_ranges translate_addr_direct cfg cs priv sbuf tlb ((va, len) :: rest) reads2 result2 ->
  bus_txns_step (ram_bus_step base size) reads1 ram ram ->
  bus_txns_step (ram_bus_step base size) reads2 ram ram ->
  exists walk trans_result,
    translate_addr_direct cfg cs tlb priv AccLoad va walk trans_result /\
    exists suffix1 suffix2,
      reads1 = walk ++ suffix1 /\ reads2 = walk ++ suffix2.
Proof.
  intros Hleft Hright Hbus1 Hbus2.
  destruct (scalar_direct_read_ranges_first_translation_view cfg cs priv sbuf tlb va len rest
    reads1 result1 Hleft) as (walk1 & suffix1 & trans1 & Htrans1 & Hshape1).
  destruct (scalar_direct_read_ranges_first_translation_view cfg cs priv sbuf tlb va len rest
    reads2 result2 Hright) as (walk2 & suffix2 & trans2 & Htrans2 & Hshape2).
  pose proof (scalar_source_translation_only_loads cfg cs tlb priv AccLoad va walk1 trans1 Htrans1)
    as Hwalk1_loads.
  pose proof (scalar_source_translation_only_loads cfg cs tlb priv AccLoad va walk2 trans2 Htrans2)
    as Hwalk2_loads.
  rewrite Hshape1 in Hbus1.
  rewrite Hshape2 in Hbus2.
  destruct (scalar_ram_read_prefix base size walk1 suffix1 ram ram Hwalk1_loads Hbus1)
    as (Hwalk1_bus & _).
  destruct (scalar_ram_read_prefix base size walk2 suffix2 ram ram Hwalk2_loads Hbus2)
    as (Hwalk2_bus & _).
  destruct (scalar_source_direct_translation_ram_deterministic base size ram cfg cs tlb priv
    AccLoad va walk1 trans1 walk2 trans2 Htrans1 Htrans2 Hwalk1_bus Hwalk2_bus)
    as (Hwalk_eq & Htrans_eq).
  subst walk2 trans2.
  exists walk1, trans1. split; [exact Htrans1|].
  exists suffix1, suffix2. auto.
Qed.

Lemma scalar_direct_read_ranges_first_translation_pair
    base size ram cfg cs priv sbuf tlb va len rest
    reads1 reads2 result1 result2 :
  scalar_read_ranges translate_addr_direct cfg cs priv sbuf tlb ((va, len) :: rest) reads1 result1 ->
  scalar_read_ranges translate_addr_direct cfg cs priv sbuf tlb ((va, len) :: rest) reads2 result2 ->
  bus_txns_step (ram_bus_step base size) reads1 ram ram ->
  bus_txns_step (ram_bus_step base size) reads2 ram ram ->
  exists walk1 trans1 walk2 trans2 suffix1 suffix2,
    translate_addr_direct cfg cs tlb priv AccLoad va walk1 trans1 /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk2 trans2 /\
    walk1 = walk2 /\ trans1 = trans2 /\
    reads1 = walk1 ++ suffix1 /\ reads2 = walk2 ++ suffix2.
Proof.
  intros Hleft Hright Hbus1 Hbus2.
  destruct (scalar_direct_read_ranges_first_translation_view cfg cs priv sbuf tlb va len rest
    reads1 result1 Hleft) as (walk1 & suffix1 & trans1 & Htrans1 & Hshape1).
  destruct (scalar_direct_read_ranges_first_translation_view cfg cs priv sbuf tlb va len rest
    reads2 result2 Hright) as (walk2 & suffix2 & trans2 & Htrans2 & Hshape2).
  pose proof (scalar_source_translation_only_loads cfg cs tlb priv AccLoad va walk1 trans1 Htrans1)
    as Hwalk1_loads.
  pose proof (scalar_source_translation_only_loads cfg cs tlb priv AccLoad va walk2 trans2 Htrans2)
    as Hwalk2_loads.
  rewrite Hshape1 in Hbus1. rewrite Hshape2 in Hbus2.
  destruct (scalar_ram_read_prefix base size walk1 suffix1 ram ram Hwalk1_loads Hbus1)
    as (Hwalk1_bus & _).
  destruct (scalar_ram_read_prefix base size walk2 suffix2 ram ram Hwalk2_loads Hbus2)
    as (Hwalk2_bus & _).
  destruct (scalar_source_direct_translation_ram_deterministic base size ram cfg cs tlb priv
    AccLoad va walk1 trans1 walk2 trans2 Htrans1 Htrans2 Hwalk1_bus Hwalk2_bus)
    as (Hwalk_eq & Htrans_eq).
  exists walk1, trans1, walk2, trans2, suffix1, suffix2.
  repeat split; assumption.
Qed.
