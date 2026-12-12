(** * Relate a routed source LOAD retirement to the canonical RAM load *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Platform Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart Decode FloatOps Ast Sv39.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary ScalarAccessSourceLoadDeterminism
  ScalarAccessSourceLoadRoutedBusStepClassifier.

Theorem scalar_source_load_routed_bus_step_matches_canonical_data
    `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    (base size : Z) (h : HartState) (ram : RamState)
    {S : Type} (route : BusSlaveRel S) (start finish : S)
    (canonical_fetch_txns canonical_data_txns event_txns : list BusTxn)
    (raw : word32) (w : AccessWidth) (signed : bool) (rd rs : reg_id)
    (imm : word64) (canonical_tlb : TlbState) (canonical_ic : ICacheState)
    (canonical_bytes : list byte) (canonical_data_tlb : TlbState)
    (boundary : HartState) :
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains base size pa W2 = true) ->
  (forall fetch_txns result s1,
    fetch_instr_direct cfg h fetch_txns result ->
    bus_txns_step route fetch_txns start s1 ->
    bus_txns_step (ram_bus_step base size) fetch_txns ram ram /\ s1 = start) ->
  (forall fetch_txns data_txns bytes data_tlb,
    event_txns = fetch_txns ++ data_txns ->
    load_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h)
      (hart_sbuf h) canonical_tlb (bv_add (read_xreg h rs) imm) w data_txns
      (LoadOk bytes data_tlb) ->
    bus_txns_step route data_txns start finish ->
    exists ram1, bus_txns_step (ram_bus_step base size) data_txns ram ram1 /\
      finish = start) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  fetch_instr_direct cfg h canonical_fetch_txns
    (FetchOk 4 raw (Some (I_Load w signed rd rs imm)) canonical_tlb canonical_ic) ->
  bus_txns_step (ram_bus_step base size) canonical_fetch_txns ram ram ->
  load_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) (hart_sbuf h)
    canonical_tlb (bv_add (read_xreg h rs) imm) w canonical_data_txns
    (LoadOk canonical_bytes canonical_data_tlb) ->
  bus_txns_step (ram_bus_step base size) canonical_data_txns ram ram ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HRetired, HBus event_txns) boundary ->
  bus_txns_step route event_txns start finish ->
  exists fetch_txns data_txns actual_ic,
    fetch_instr_direct cfg h fetch_txns
      (FetchOk 4 raw (Some (I_Load w signed rd rs imm)) canonical_tlb actual_ic) /\
    load_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) (hart_sbuf h)
      canonical_tlb (bv_add (read_xreg h rs) imm) w data_txns
      (LoadOk canonical_bytes canonical_data_tlb) /\
    event_txns = fetch_txns ++ data_txns /\
    bus_txns_step (ram_bus_step base size) fetch_txns ram ram /\
    data_txns = canonical_data_txns /\
    bus_txns_step (ram_bus_step base size) data_txns ram ram /\
    finish = start /\
    boundary = retire_to
      (write_xreg (set_icache (set_tlb h canonical_data_tlb) actual_ic) rd
        (if signed then le_bytes_to_sext64 w canonical_bytes
                   else le_bytes_to_word64 canonical_bytes))
      (bv_add_Z (hart_pc h) 4).
Proof.
  intros Hrange Hfetch_reflect Hdata_reflect Hcoherent Hfetch_canonical
    Hfetch_canonical_bus Hload_canonical Hdata_canonical_bus Hstep Hroute_event.
  destruct (scalar_source_load_routed_bus_step_classified cfg irqs mtime base size h ram
    route start finish canonical_fetch_txns event_txns raw w signed rd rs imm
    canonical_tlb canonical_ic boundary Hrange Hfetch_reflect Hcoherent
    Hfetch_canonical Hfetch_canonical_bus Hstep Hroute_event)
    as (fetch_txns & data_txns & actual_tlb & actual_ic & bytes & data_tlb &
        Hfetch & Hload & Hevent & Hfetch_bus & Htlb & Hroute_data & Hboundary).
  subst actual_tlb.
  destruct (Hdata_reflect fetch_txns data_txns bytes data_tlb Hevent Hload
    Hroute_data) as (ram1 & Hdata_bus & Hfinish).
  destruct (scalar_direct_load_ram_outcome_deterministic base size ram cfg
    (hart_csr h) (hart_priv h) (hart_sbuf h) canonical_tlb (bv_add (read_xreg h rs) imm) w
    data_txns canonical_data_txns (LoadOk bytes data_tlb)
    (LoadOk canonical_bytes canonical_data_tlb) ram1 ram Hload Hload_canonical
    Hdata_bus Hdata_canonical_bus) as (Htxns & Houtcome & -> & _).
  inversion Houtcome; subst bytes data_tlb.
  exists fetch_txns, data_txns, actual_ic.
  repeat split; try assumption; try reflexivity.
Qed.
