(** * RAM-backed direct fetches with exact slot/set TLB agreement

    This file lifts the proof-only sequential slot machine through
    `fetch_half_direct` and `fetch_instr_direct`.  Successful translations
    retain exact slot/set correspondence; a fault in the high half preserves
    the TLB produced by the low-half fetch. *)
From Stdlib Require Import List ZArith Bool Lia.
From stdpp Require Import gmap sets bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Decode Sv39.
From RocqVMProofs.SailEquiv Require Import TlbBoundaryPolicy DirectTlbInvariant
  DirectSlotsCompatibility ICacheBoundary BareFetch RamChunks.

Import ListNotations.
Open Scope Z_scope.

(** A direct-policy halfword fetch consumes the same RAM trace as the relaxed
    helper, but its translation is tied to the exact post-slot TLB set. *)
Lemma slot_ram_fetch_half_direct cfg cs priv va pa slots slots' tlb ic pte_txns
    base size ram :
  slot_set_exact slots tlb ->
  translate_addr_slots cfg cs priv AccFetch va slots pte_txns (inl pa) slots' ->
  fetch_permission cfg cs priv pa ->
  range_contains base size pa W2 = true ->
  bus_txns_step (ram_bus_step base size) pte_txns ram ram ->
  icache_byte_matches_ram ram ic ->
  let txns := pte_txns ++ [ram_read_txn ram RFetch (pa, W2)] in
  let ic' := icache_insert_half ic pa (ram_half ram pa) in
  exists tlb',
    fetch_half_direct cfg cs tlb ic priv va txns
      (HalfOk (ram_half ram pa) tlb' ic') /\
    bus_txns_step (ram_bus_step base size) txns ram ram /\
    slot_set_exact slots' tlb' /\ icache_byte_matches_ram ram ic'.
Proof.
  intros Hexact Hslots [Hpmp Hpma] Hrange Hbus Hcoh txns ic'.
  destruct (translate_addr_slots_direct_exact cfg cs priv AccFetch va
      slots tlb pte_txns (inl pa) slots' Hexact Hslots)
    as (tlb' & Hexact' & Htrans).
  exists tlb'. split.
  - unfold txns, ic'. eapply FetchHalf_BusOk; eassumption.
  - split.
    + unfold txns. eapply bus_txns_step_append; [exact Hbus |].
      cbn [ram_read_txn]. econstructor; [now apply Ram_Load | constructor].
    + split; [exact Hexact' |].
      now apply icache_insert_ram_half_preserves_bytes.
Qed.

(** A 32-bit instruction fetch with two successful slot translations. Exact
    correspondence is threaded through each half independently; the second
    half consumes the direct TLB resulting from the first. *)
Theorem slot_fetch32_ram_direct cfg h slots slots1 slots2 pa1 pa2 pte1 pte2
    ram base size :
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  bv_bit pc 0 = false ->
  is_compressed (ram_half ram pa1) = false ->
  slot_set_exact slots (hart_tlb h) ->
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
    fetch_instr_direct cfg h txns (FetchOk 4 word (decode32 word) tlb' ic2) /\
    bus_txns_step (ram_bus_step base size) txns ram ram /\
    slot_set_exact slots2 tlb' /\ icache_byte_matches_ram ram ic2.
Proof.
  intros pc hi cs priv Halign Hwidth Hexact Hcache Hslot1 Hslot2
    Hperm1 Hperm2 Hrange1 Hrange2 Hbus1 Hbus2 txns word ic1 ic2.
  destruct (slot_ram_fetch_half_direct cfg cs priv pc pa1 slots slots1
      (hart_tlb h) (hart_icache h) pte1 base size ram Hexact Hslot1
      Hperm1 Hrange1 Hbus1 Hcache)
    as (tlb1 & Hhalf1 & Hread1 & Hexact1 & Hcoh1).
  destruct (slot_ram_fetch_half_direct cfg cs priv hi pa2 slots1 slots2
      tlb1 ic1 pte2 base size ram Hexact1 Hslot2 Hperm2 Hrange2 Hbus2 Hcoh1)
    as (tlb2 & Hhalf2 & Hread2 & Hexact2 & Hcoh2).
  exists tlb2. split.
  - unfold txns, word. eapply Fetch_32Ok; eassumption.
  - split; [unfold txns; eapply bus_txns_step_append; [exact Hread1 | exact Hread2] |].
    split; assumption.
Qed.

(** When the high half translates to a fault, the low-half translation may
    already have filled a slot. The exact TLB after the instruction fault is
    therefore the low-half TLB, and it remains exactly the set represented by
    the unchanged slot table. *)
Theorem slot_fetch_high_translation_fault_direct cfg h slots slots1 slots2 pa
    pte1 pte2 exc ram base size :
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  bv_bit pc 0 = false ->
  is_compressed (ram_half ram pa) = false ->
  slot_set_exact slots (hart_tlb h) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  translate_addr_slots cfg cs priv AccFetch pc slots pte1 (inl pa) slots1 ->
  translate_addr_slots cfg cs priv AccFetch hi slots1 pte2 (inr exc) slots2 ->
  fetch_permission cfg cs priv pa ->
  range_contains base size pa W2 = true ->
  bus_txns_step (ram_bus_step base size) pte1 ram ram ->
  bus_txns_step (ram_bus_step base size) pte2 ram ram ->
  let txns := (pte1 ++ [ram_read_txn ram RFetch (pa, W2)]) ++ pte2 in
  exists tlb',
    fetch_instr_direct cfg h txns (FetchFault exc hi tlb') /\
    bus_txns_step (ram_bus_step base size) txns ram ram /\
    slot_set_exact slots2 tlb'.
Proof.
  intros pc hi cs priv Halign Hwidth Hexact Hcache Hslot1 Hslot2 Hperm Hrange
    Hbus1 Hbus2 txns.
  destruct (slot_ram_fetch_half_direct cfg cs priv pc pa slots slots1
      (hart_tlb h) (hart_icache h) pte1 base size ram Hexact Hslot1 Hperm
      Hrange Hbus1 Hcache)
    as (tlb1 & Hhalf & Hread & Hexact1 & _).
  assert (Hslots_same : slots2 = slots1).
  { inversion Hslot2; subst; reflexivity. }
  subst slots2.
  destruct (translate_addr_slots_direct_exact cfg cs priv AccFetch hi
      slots1 tlb1 pte2 (inr exc) slots1 Hexact1 Hslot2)
    as (_ & _ & Htrans_fault).
  exists tlb1. split.
  - unfold txns. eapply Fetch_HiFault.
    + exact Halign.
    + exact Hhalf.
    + exact Hwidth.
    + eapply FetchHalf_TransFault. exact Htrans_fault.
  - split.
    + unfold txns. eapply bus_txns_step_append; [exact Hread | exact Hbus2].
    + exact Hexact1.
Qed.
