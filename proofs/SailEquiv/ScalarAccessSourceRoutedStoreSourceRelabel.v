(** Pure source-level STORE relabeling.  The classified actual direct-RAM
    fetch/store witnesses are also the canonical witnesses supplied to the
    typed source macro.  Consequently store determinism pins its body RAM and
    fetch determinism pins its resulting I-cache. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Platform Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart Decode FloatOps Ast Sv39.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary.
From RocqVMProofs.SailEquiv Require Import RamChunks.
From RocqVMProofs.SailEquiv Require Import StoreBuffer.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessSourceStoreRetiredBodyExtract
  ScalarAccessSourceFetchICacheDeterminism.

Import ListNotations.
Open Scope Z_scope.

Section StoreRelabel.
Context `{FloatOps}.

Theorem scalar_source_routed_store_source_relabel
    (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64) (base size : Z)
    (h : HartState) (ram : RamState)
    (raw : word32) (w : AccessWidth) (rs1 rs2 : reg_id) (imm : word64)
    (tlb : TlbState) (ic : ICacheState)
    (sbuf : list StoreBufEntry) (data_tlb : TlbState)
    (data : list BusTxn) (body_ram : RamState) (fetch : list BusTxn)
    (typed_macro_txns : list BusTxn) (typed_final_h : HartState)
    (typed_final_ram : RamState)
    (event_txns : list BusTxn) (boundary : HartState) :
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
      range_contains base size pa W2 = true) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  hart_sbuf h = [] ->
  decode32 raw = Some (I_Store w rs1 rs2 imm) ->
  fetch_instr_direct cfg h fetch
    (FetchOk 4 raw (Some (I_Store w rs1 rs2 imm)) tlb ic) ->
  bus_txns_step (ram_bus_step base size) fetch ram ram ->
  store_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h)
    (hart_sbuf h) tlb (bv_add (read_xreg h rs1) imm) w
    (word_to_le_bytes w (read_xreg h rs2)) data (StoreOk sbuf data_tlb) ->
  bus_txns_step (ram_bus_step base size) data ram body_ram ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime (ram_bus_step base size)
    h ram (mkHartMacroObservation HRetired typed_macro_txns)
    typed_final_h typed_final_ram ->
  event_txns = fetch ++ data ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HRetired, HBus event_txns) boundary ->
  boundary = retire_to
    (set_sbuf (set_icache (set_tlb h data_tlb) ic) sbuf)
    (bv_add_Z (hart_pc h) 4) ->
  exists direct_macro_txns,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime
      (ram_bus_step base size) h ram
      (mkHartMacroObservation HRetired direct_macro_txns)
      (set_sbuf boundary []) typed_final_ram /\
    set_sbuf boundary [] = typed_final_h /\
    direct_macro_txns = event_txns ++ map drain_txn (hart_sbuf boundary).
Proof.
  intros Hrange Hcoherent Hempty Hdecode Hfetch Hfetch_bus Hstore Hstore_bus
    Htyped_macro Hevent Hstep Hboundary.
  destruct (scalar_source_store_retired_body_extract
      cfg irqs mtime base size h ram raw w rs1 rs2 imm tlb ic sbuf data_tlb
      data body_ram fetch typed_macro_txns typed_final_h typed_final_ram
      Hrange Hcoherent Hfetch Hfetch_bus Hstore Hstore_bus Htyped_macro)
    as (typed_fetch & typed_data & typed_fetch_tlb & typed_ic & typed_sbuf
      & typed_data_tlb & typed_body_ram & typed_event & typed_boundary
      & typed_drain & typed_middle & Htyped_fetch & Htyped_store
      & Htyped_data_eq & Htyped_sbuf_eq & Htyped_data_tlb_eq
      & Htyped_fetch_bus & Htyped_data_bus & Htyped_body_eq & Htyped_middle_eq
      & Htyped_tlb_eq & Htyped_boundary & Htyped_step & Htyped_event_split
      & Htyped_event_bus & Htyped_drain_eq & Htyped_drain_bus
      & Htyped_macro_split & Htyped_final_h_eq).
  assert (Htyped_fetch' : fetch_instr_direct cfg h typed_fetch
      (FetchOk 4 raw (decode32 raw) typed_fetch_tlb typed_ic)).
  { rewrite Hdecode. exact Htyped_fetch. }
  assert (Hfetch' : fetch_instr_direct cfg h fetch
      (FetchOk 4 raw (decode32 raw) tlb ic)).
  { rewrite Hdecode. exact Hfetch. }
  pose proof (scalar_source_coherent_base_fetch_icache_deterministic
      cfg h base size ram typed_fetch raw typed_fetch_tlb typed_ic
      fetch raw tlb ic ram ram Hrange Hcoherent Htyped_fetch' Hfetch'
      Htyped_fetch_bus Hfetch_bus) as Hic.
  assert (Hboundary_eq : boundary = typed_boundary).
  { rewrite Hboundary, Htyped_boundary, Hic, Htyped_sbuf_eq, Htyped_data_tlb_eq. reflexivity. }
  assert (Hevent_bus : bus_txns_step (ram_bus_step base size)
      event_txns ram body_ram).
  { rewrite Hevent. eapply bus_txns_step_append; eassumption. }
  exists (event_txns ++ map drain_txn (hart_sbuf boundary)). split.
  - eapply LabeledMacro with (outcome := HRetired) (event := HBus event_txns)
      (h1 := boundary) (b1 := body_ram) (b2 := typed_final_ram).
    + exact Hempty.
    + apply LabeledBoundaryBus. exact Hstep.
    + exact Hevent_bus.
    + rewrite Hboundary_eq, <- Htyped_drain_eq, <- Htyped_body_eq, <- Htyped_middle_eq. exact Htyped_drain_bus.
  - split.
    + rewrite Hboundary_eq, Htyped_final_h_eq. reflexivity.
    + reflexivity.
Qed.

End StoreRelabel.
