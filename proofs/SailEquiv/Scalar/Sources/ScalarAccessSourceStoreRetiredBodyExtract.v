(** Extract the actual direct-RAM STORE body from a retired labelled macro.
    The fetched instruction is pinned by a canonical fetch; route reflection
    is the identity because this macro is already on the RAM bus. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Platform Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart Decode FloatOps Ast Sv39.
From RocqVMProofs.SailEquiv Require Import
  SeqMacroOutcome StoreBuffer ICacheBoundary
  ScalarAccessSourceLabeledMacroRetiredComponents
  ScalarAccessSourceStoreRoutedBusStepClassifier
  ScalarAccessSourceStoreDeterminism
  ScalarAccessSourceFetchObservationDeterminism.

Import ListNotations.

Theorem scalar_source_store_retired_body_extract `{FloatOps}
    (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    (base size : Z) (h : HartState) (ram : RamState)
    (raw : word32) (w : AccessWidth) (rs1 rs2 : reg_id) (imm : word64)
    (canonical_tlb : TlbState) (canonical_ic : ICacheState)
    (canonical_sbuf : list StoreBufEntry) (canonical_data_tlb : TlbState)
    (canonical_data : list BusTxn) (canonical_ram : RamState)
    (canonical_fetch : list BusTxn) (macro_txns : list BusTxn)
    (hfinal : HartState) (ram_final : RamState) :
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
      range_contains base size pa W2 = true) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  fetch_instr_direct cfg h canonical_fetch
    (FetchOk 4 raw (Some (I_Store w rs1 rs2 imm)) canonical_tlb canonical_ic) ->
  bus_txns_step (ram_bus_step base size) canonical_fetch ram ram ->
  store_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h)
    (hart_sbuf h) canonical_tlb (bv_add (read_xreg h rs1) imm) w
    (word_to_le_bytes w (read_xreg h rs2)) canonical_data
    (StoreOk canonical_sbuf canonical_data_tlb) ->
  bus_txns_step (ram_bus_step base size) canonical_data ram canonical_ram ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime
    (ram_bus_step base size) h ram
    (mkHartMacroObservation HRetired macro_txns) hfinal ram_final ->
  exists fetched data actual_tlb actual_ic sbuf data_tlb body_ram
      event_txns boundary drain_txns middle,
    fetch_instr_direct cfg h fetched
      (FetchOk 4 raw (Some (I_Store w rs1 rs2 imm)) actual_tlb actual_ic) /\
    store_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h)
      (hart_sbuf h) actual_tlb (bv_add (read_xreg h rs1) imm) w
      (word_to_le_bytes w (read_xreg h rs2)) data (StoreOk sbuf data_tlb) /\
    data = canonical_data /\
    sbuf = canonical_sbuf /\ data_tlb = canonical_data_tlb /\
    bus_txns_step (ram_bus_step base size) fetched ram ram /\
    bus_txns_step (ram_bus_step base size) data ram body_ram /\
    body_ram = canonical_ram /\ middle = body_ram /\
    actual_tlb = canonical_tlb /\
    boundary = retire_to
      (set_sbuf (set_icache (set_tlb h data_tlb) actual_ic) sbuf)
      (bv_add_Z (hart_pc h) 4) /\
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h
      (HRetired, HBus event_txns) boundary /\
    event_txns = fetched ++ data /\
    bus_txns_step (ram_bus_step base size) event_txns ram middle /\
    drain_txns = map drain_txn (hart_sbuf boundary) /\
    bus_txns_step (ram_bus_step base size) drain_txns middle ram_final /\
    macro_txns = event_txns ++ drain_txns /\
    hfinal = set_sbuf boundary [].
Proof.
  intros Hrange Hcoherent Hcanonical_fetch Hcanonical_fetch_bus
    Hcanonical_store Hcanonical_store_bus Hmacro.
  destruct (scalar_source_labeled_macro_retired_components
      cfg irqs mtime base size h ram hfinal ram_final macro_txns Hmacro)
    as (event_txns & boundary & drain_txns & middle & Hstep & Hevent_bus
      & Hdrain_bus & Hfinal_h & Hdrain_eq & Hmacro_eq).
  assert (Hfetch_reflect : forall txns result next,
      fetch_instr_direct cfg h txns result ->
      bus_txns_step (ram_bus_step base size) txns ram next ->
      bus_txns_step (ram_bus_step base size) txns ram ram /\ next = ram).
  { intros txns result next Hfetch Hbus.
    pose proof (scalar_source_fetch_ram_preserved cfg h base size txns result
      ram next Hfetch Hbus) as Heq.
    subst next. exact (conj Hbus eq_refl). }
  destruct (scalar_source_store_routed_bus_step_classified
      cfg irqs mtime base size h ram (ram_bus_step base size) ram middle
      canonical_fetch event_txns raw w rs1 rs2 imm canonical_tlb canonical_ic
      boundary Hrange Hfetch_reflect Hcoherent Hcanonical_fetch
      Hcanonical_fetch_bus Hstep Hevent_bus)
    as (fetched & data & actual_tlb & actual_ic & sbuf & data_tlb
      & Hfetch & Hstore & Hsplit & Hfetch_bus & Htlb
      & Hdata_bus & Hboundary).
  assert (Hstore' : store_scalar_using translate_addr_direct cfg
      (hart_csr h) (hart_priv h) (hart_sbuf h) canonical_tlb
      (bv_add (read_xreg h rs1) imm) w (word_to_le_bytes w (read_xreg h rs2))
      data (StoreOk sbuf data_tlb)).
  { rewrite <- Htlb. exact Hstore. }
  destruct (scalar_direct_store_ram_outcome_deterministic base size cfg
      (hart_csr h) (hart_priv h) (hart_sbuf h) canonical_tlb
      (bv_add (read_xreg h rs1) imm) w (word_to_le_bytes w (read_xreg h rs2))
      data canonical_data (StoreOk sbuf data_tlb)
      (StoreOk canonical_sbuf canonical_data_tlb) ram middle canonical_ram
      Hstore' Hcanonical_store Hdata_bus Hcanonical_store_bus)
    as (Hdata_eq & Houtcome_eq & Hram_eq).
  injection Houtcome_eq as Hsbuf Hdata_tlb.
  exists fetched, data, actual_tlb, actual_ic, sbuf, data_tlb, middle,
    event_txns, boundary, drain_txns, middle.
  repeat apply conj; try assumption; try reflexivity.
Qed.
