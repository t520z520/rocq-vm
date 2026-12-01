From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart Decode.
From RocqVMProofs.SailEquiv Require Import RamChunks.

Import ListNotations.
Open Scope Z_scope.

Definition ram_half (ram : RamState) (pa : paddr) : word16 :=
  bv_extract 0 16 (le_bytes_to_word64 (mem_read_bytes ram pa 2)).

Definition ram_word32 ram pa : word32 :=
  bv_concat 32 (ram_half ram (bv_add_Z pa 2)) (ram_half ram pa).

Definition fetch32_txns ram pa : list BusTxn :=
  [ram_read_txn ram RFetch (pa, W2);
   ram_read_txn ram RFetch (bv_add_Z pa 2, W2)].

Definition fetch_permission cfg cs priv pa :=
  pmp_check (csr_pmp cs) priv pa W2 AccFetch = true /\
  pma_check_access cfg pa W2 AccFetch false false <> None.

Local Lemma fetch_half_bare cfg cs tlb ic priv pa ram :
  translation_active cs (effective_priv cs priv AccFetch) = false ->
  fetch_permission cfg cs priv pa ->
  fetch_half cfg cs tlb ic priv pa [ram_read_txn ram RFetch (pa, W2)]
    (HalfOk (ram_half ram pa) tlb (icache_insert_half ic pa (ram_half ram pa))).
Proof.
  intros Hbare [Hpmp Hpma]. eapply FetchHalf_BusOk with (txns := []).
  - now apply Trans_Bare.
  - exact Hpmp.
  - exact Hpma.
Qed.

(* A legal fresh fetch of two halfwords. It does not claim that a cache hit
   also emits these transactions, or that fetch is deterministic. *)
Theorem fetch32_bare_ram cfg h ram base size :
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  bv_bit pc 0 = false ->
  is_compressed (ram_half ram pc) = false ->
  translation_active cs (effective_priv cs priv AccFetch) = false ->
  fetch_permission cfg cs priv pc ->
  fetch_permission cfg cs priv hi ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  exists ic,
    fetch_instr cfg h (fetch32_txns ram pc)
      (FetchOk 4 (ram_word32 ram pc) (decode32 (ram_word32 ram pc)) (hart_tlb h) ic) /\
    bus_txns_step (ram_bus_step base size) (fetch32_txns ram pc) ram ram.
Proof.
  intros pc hi cs priv Halign Hword Hbare Hlo Hhi Hrlo Hrhi.
  eexists. split.
  - unfold fetch32_txns, ram_word32.
    eapply Fetch_32Ok with
      (txns1 := [ram_read_txn ram RFetch (pc, W2)])
      (txns2 := [ram_read_txn ram RFetch (hi, W2)]);
      [exact Halign | | exact Hword |];
      now apply fetch_half_bare.
  - unfold fetch32_txns. cbn [ram_read_txn].
    econstructor; [now apply Ram_Load |].
    econstructor; [now apply Ram_Load | constructor].
Qed.
