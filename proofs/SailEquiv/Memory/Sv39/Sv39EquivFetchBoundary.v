From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 Decode.
From RocqVMProofs.SailEquiv Require Import TlbBoundaryPolicy ICacheBoundary
  BareFetch RamChunks.

Import ListNotations.
Open Scope Z_scope.

Lemma slot_translation_fault_refines_set cfg cs priv acc va slots tlb txns exc slots' :
  sv39_slot_set_refines slots tlb ->
  translate_addr_slots cfg cs priv acc va slots txns (inr exc) slots' ->
  sv39_slot_set_refines slots' tlb /\
  translate_addr cfg cs tlb priv acc va txns (TransFault exc).
Proof.
  intros Href Hslots. split.
  - inversion Hslots; subst; assumption.
  - destruct (translate_addr_slots_refines_set cfg cs priv acc va
      slots tlb txns (inr exc) slots' Href Hslots) as (unused & _ & Htrans).
    exact Htrans.
Qed.

(* This constructs one bus-backed witness of the relaxed halfword fetch
   using exactly the address and page-table trace selected by the slots. *)
Lemma slot_ram_fetch_half cfg cs priv va pa slots slots' tlb ic pte_txns
    base size ram :
  sv39_slot_set_refines slots tlb ->
  translate_addr_slots cfg cs priv AccFetch va slots pte_txns (inl pa) slots' ->
  fetch_permission cfg cs priv pa ->
  range_contains base size pa W2 = true ->
  bus_txns_step (ram_bus_step base size) pte_txns ram ram ->
  icache_byte_matches_ram ram ic ->
  let txns := pte_txns ++ [ram_read_txn ram RFetch (pa, W2)] in
  let ic' := icache_insert_half ic pa (ram_half ram pa) in
  exists tlb',
    fetch_half cfg cs tlb ic priv va txns (HalfOk (ram_half ram pa) tlb' ic') /\
    bus_txns_step (ram_bus_step base size) txns ram ram /\
    sv39_slot_set_refines slots' tlb' /\
    icache_byte_matches_ram ram ic'.
Proof.
  intros Href Hslots [Hpmp Hpma] Hrange Hbus Hcoh txns ic'.
  destruct (translate_addr_slots_refines_set cfg cs priv AccFetch va
    slots tlb pte_txns (inl pa) slots' Href Hslots) as (tlb' & Href' & Htrans).
  exists tlb'. split.
  - unfold txns, ic'.
    eapply FetchHalf_BusOk; eassumption.
  - split.
    + unfold txns. eapply bus_txns_step_append; [exact Hbus |].
      cbn [ram_read_txn]. econstructor; [now apply Ram_Load | constructor].
    + split; [exact Href' |].
      now apply icache_insert_ram_half_preserves_bytes.
Qed.

(* The first fetch may fill a slot before translation of the second
   halfword fails. The step preserves this fill in the fault result. *)
Theorem slot_fetch_high_translation_fault cfg h slots slots1 slots2 pa
    pte1 pte2 exc ram base size :
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  bv_bit pc 0 = false ->
  is_compressed (ram_half ram pa) = false ->
  sv39_slot_set_refines slots (hart_tlb h) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  translate_addr_slots cfg cs priv AccFetch pc slots pte1 (inl pa) slots1 ->
  translate_addr_slots cfg cs priv AccFetch hi slots1 pte2 (inr exc) slots2 ->
  fetch_permission cfg cs priv pa ->
  range_contains base size pa W2 = true ->
  bus_txns_step (ram_bus_step base size) pte1 ram ram ->
  bus_txns_step (ram_bus_step base size) pte2 ram ram ->
  let txns := (pte1 ++ [ram_read_txn ram RFetch (pa, W2)]) ++ pte2 in
  exists tlb',
    fetch_instr cfg h txns (FetchFault exc hi tlb') /\
    bus_txns_step (ram_bus_step base size) txns ram ram /\
    sv39_slot_set_refines slots2 tlb'.
Proof.
  intros pc hi cs priv Halign Hwidth Href Hcache Hslot1 Hslot2 Hperm Hrange
    Hbus1 Hbus2 txns.
  destruct (slot_ram_fetch_half cfg cs priv pc pa slots slots1 (hart_tlb h)
    (hart_icache h) pte1 base size ram Href Hslot1 Hperm Hrange Hbus1 Hcache)
    as (tlb1 & Hhalf & Hread & Href1 & _).
  destruct (slot_translation_fault_refines_set cfg cs priv AccFetch hi
    slots1 tlb1 pte2 exc slots2 Href1 Hslot2) as [Href2 Htrans].
  exists tlb1. split.
  - unfold txns. eapply Fetch_HiFault.
    + exact Halign.
    + exact Hhalf.
    + exact Hwidth.
    + now apply FetchHalf_TransFault.
  - split; [eapply bus_txns_step_append; eassumption | exact Href2].
Qed.

Theorem slot_fetch32_ram cfg h slots slots1 slots2 pa1 pa2 pte1 pte2 ram base size :
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  bv_bit pc 0 = false ->
  is_compressed (ram_half ram pa1) = false ->
  sv39_slot_set_refines slots (hart_tlb h) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  translate_addr_slots cfg cs priv AccFetch pc slots pte1 (inl pa1) slots1 ->
  translate_addr_slots cfg cs priv AccFetch hi slots1 pte2 (inl pa2) slots2 ->
  fetch_permission cfg cs priv pa1 ->
  fetch_permission cfg cs priv pa2 ->
  range_contains base size pa1 W2 = true ->
  range_contains base size pa2 W2 = true ->
  bus_txns_step (ram_bus_step base size) pte1 ram ram ->
  bus_txns_step (ram_bus_step base size) pte2 ram ram ->
  let txns := (pte1 ++ [ram_read_txn ram RFetch (pa1, W2)]) ++
    (pte2 ++ [ram_read_txn ram RFetch (pa2, W2)]) in
  let word := bv_concat 32 (ram_half ram pa2) (ram_half ram pa1) in
  let ic1 := icache_insert_half (hart_icache h) pa1 (ram_half ram pa1) in
  let ic2 := icache_insert_half ic1 pa2 (ram_half ram pa2) in
  exists tlb',
    fetch_instr cfg h txns (FetchOk 4 word (decode32 word) tlb' ic2) /\
    bus_txns_step (ram_bus_step base size) txns ram ram /\
    sv39_slot_set_refines slots2 tlb' /\
    icache_byte_matches_ram ram ic2.
Proof.
  intros pc hi cs priv Halign Hwidth Href Hcache Hslot1 Hslot2 Hperm1 Hperm2
    Hrange1 Hrange2 Hbus1 Hbus2 txns word ic1 ic2.
  destruct (slot_ram_fetch_half cfg cs priv pc pa1 slots slots1 (hart_tlb h)
    (hart_icache h) pte1 base size ram Href Hslot1 Hperm1 Hrange1 Hbus1 Hcache)
    as (tlb1 & Hhalf1 & Hread1 & Href1 & Hcoh1).
  destruct (slot_ram_fetch_half cfg cs priv hi pa2 slots1 slots2 tlb1 ic1
    pte2 base size ram Href1 Hslot2 Hperm2 Hrange2 Hbus2 Hcoh1)
    as (tlb2 & Hhalf2 & Hread2 & Href2 & Hcoh2).
  exists tlb2. split.
  - unfold txns, word. eapply Fetch_32Ok; eassumption.
  - split; [eapply bus_txns_step_append; eassumption | auto].
Qed.
