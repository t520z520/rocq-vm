(** * Determinism of successful source RAM scalar reads *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceTranslationDeterminism
  ScalarAccessSourceFetchReadPrefix.

Import ListNotations.
Open Scope Z_scope.

(** A successful chunk trace is fixed by the checks and the RAM responses.
    This lemma keeps the complete served trace as part of the result. *)
Theorem scalar_read_chunks_success_ram_deterministic base size sbuf checks ram
    reads1 reads2 bytes1 bytes2 :
  scalar_read_chunks sbuf checks reads1 (inl bytes1) ->
  scalar_read_chunks sbuf checks reads2 (inl bytes2) ->
  bus_txns_step (ram_bus_step base size) reads1 ram ram ->
  bus_txns_step (ram_bus_step base size) reads2 ram ram ->
  reads1 = reads2 /\ bytes1 = bytes2.
Proof.
  intro Hchunks1.
  remember (inl bytes1) as out eqn:Hout in Hchunks1.
  revert bytes1 Hout reads2 bytes2.
  induction Hchunks1 as
    [|pa w rest
    |pa w rest
    |pa w rest value txns result Htail IH];
    intros bytes1 Hout reads2 bytes2 Hchunks2 Hbus1 Hbus2; try discriminate.
  - inversion Hchunks2; subst. cbn in Hout. inversion Hout. split; reflexivity.
  - destruct result as [tailbytes|fault]; cbn in Hout; [|discriminate].
    inversion Hchunks2; subst.
    destruct (scalar_ram_load_trace_head base size pa w RData ram (BusOk value) txns ram Hbus1)
      as (Hreply1 & Htailbus1).
    destruct (scalar_ram_load_trace_head base size pa w RData ram (BusOk value0) txns0 ram Hbus2)
      as (Hreply2 & Htailbus2).
    assert (Hvalue : value = value0) by congruence.
    subst value0.
    destruct result as [tailbytes2|fault]; cbn in H4; [|discriminate].
    injection Hout as Hbytes1.
    injection H4 as Hbytes2.
    destruct (IH tailbytes eq_refl txns0 tailbytes2 H3 Htailbus1 Htailbus2)
      as (Htraces & Hbytes).
    subst txns0. split; [reflexivity|].
    rewrite <- Hbytes1, <- Hbytes2. now rewrite Hbytes.
Qed.

(** One successful source virtual fragment has a unique direct translation,
    served read trace, data, and resulting TLB, when both candidates execute
    on the same initial RAM.  This is the single-fragment head needed to lift
    the result over a fixed list of scalar read ranges. *)
Theorem scalar_source_successful_read_fragment_ram_deterministic
    base size ram cfg cs tlb priv sbuf va len
    walk1 walk2 pa1 pa2 tlb1 tlb2 attrs reads1 reads2 bytes1 bytes2 :
  translate_addr_direct cfg cs tlb priv AccLoad va walk1 (TransOk pa1 tlb1) ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk2 (TransOk pa2 tlb2) ->
  bus_txns_step (ram_bus_step base size) walk1 ram ram ->
  bus_txns_step (ram_bus_step base size) walk2 ram ram ->
  pma_check_range cfg pa1 (Z.of_nat len) AccLoad false false = Some attrs ->
  pma_check_range cfg pa2 (Z.of_nat len) AccLoad false false = Some attrs ->
  (pma_mem_type attrs = MainMemory \/ sbuf = []) ->
  scalar_read_chunks sbuf
    (scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa1 len attrs)
    reads1 (inl bytes1) ->
  scalar_read_chunks sbuf
    (scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa2 len attrs)
    reads2 (inl bytes2) ->
  bus_txns_step (ram_bus_step base size) reads1 ram ram ->
  bus_txns_step (ram_bus_step base size) reads2 ram ram ->
  walk1 = walk2 /\ pa1 = pa2 /\ tlb1 = tlb2 /\ reads1 = reads2 /\ bytes1 = bytes2.
Proof.
  intros Hwalk1 Hwalk2 Hwalkbus1 Hwalkbus2 Hpma1 Hpma2 Hmode Hchunks1 Hchunks2
    Hreadbus1 Hreadbus2.
  destruct (scalar_source_direct_translation_ram_deterministic base size ram cfg cs tlb priv
    AccLoad va walk1 (TransOk pa1 tlb1) walk2 (TransOk pa2 tlb2)
    Hwalk1 Hwalk2 Hwalkbus1 Hwalkbus2) as (Hwalk & Hresult).
  inversion Hresult; subst pa2 tlb2.
  rewrite Hpma1 in Hpma2. inversion Hpma2.
  destruct (scalar_read_chunks_success_ram_deterministic base size sbuf
    (scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa1 len attrs)
    ram reads1 reads2 bytes1 bytes2 Hchunks1 Hchunks2 Hreadbus1 Hreadbus2)
    as (Hreads & Hbytes).
  repeat split; assumption.
Qed.
