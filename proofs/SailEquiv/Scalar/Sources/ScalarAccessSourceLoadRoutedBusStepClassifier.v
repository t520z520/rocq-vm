(** * Classify an actual routed source LOAD step from its canonical fetch *)
From Stdlib Require Import List ZArith Program.Equality.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Platform Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart Decode FloatOps Ast Sv39.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary
  ScalarAccessSourceRoutedFetchClassifier.

Import ListNotations.

(** Inverting an actual retired step against a coherent, already decoded
    successful LOAD fetch.  The route reflection premise only reflects the
    instruction-fetch prefix; the returned [load_scalar_using] derivation is
    the actual data-side witness from the source constructor. *)
Theorem scalar_source_load_routed_bus_step_classified
    `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    (base size : Z) (h : HartState) (ram : RamState)
    {S : Type} (route : BusSlaveRel S) (start finish : S)
    (canonical_txns event_txns : list BusTxn) (raw : word32)
    (w : AccessWidth) (signed : bool) (rd rs : reg_id) (imm : word64)
    (canonical_tlb : TlbState) (canonical_ic : ICacheState)
    (boundary : HartState) :
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains base size pa W2 = true) ->
  (forall txns result s1,
    fetch_instr_direct cfg h txns result ->
    bus_txns_step route txns start s1 ->
    bus_txns_step (ram_bus_step base size) txns ram ram /\ s1 = start) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  fetch_instr_direct cfg h canonical_txns
    (FetchOk 4 raw (Some (I_Load w signed rd rs imm)) canonical_tlb canonical_ic) ->
  bus_txns_step (ram_bus_step base size) canonical_txns ram ram ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HRetired, HBus event_txns) boundary ->
  bus_txns_step route event_txns start finish ->
  exists fetch_txns data_txns actual_tlb actual_ic bytes data_tlb,
    fetch_instr_direct cfg h fetch_txns
      (FetchOk 4 raw (Some (I_Load w signed rd rs imm)) actual_tlb actual_ic) /\
    load_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h)
      (hart_sbuf h) actual_tlb (bv_add (read_xreg h rs) imm) w data_txns
      (LoadOk bytes data_tlb) /\
    event_txns = fetch_txns ++ data_txns /\
    bus_txns_step (ram_bus_step base size) fetch_txns ram ram /\
    actual_tlb = canonical_tlb /\
    bus_txns_step route data_txns start finish /\
    boundary = retire_to
      (write_xreg (set_icache (set_tlb h data_tlb) actual_ic) rd
        (if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes))
      (bv_add_Z (hart_pc h) 4).
Proof.
  intros Hrange Hreflect Hcoherent Hcanonical Hcanonical_bus Hstep Hbus_event.
  dependent destruction Hstep; try congruence.
  all: scalar_source_classify_by_fetch cfg h base size ram canonical_txns
    (FetchOk 4 raw (Some (I_Load w signed rd rs imm)) canonical_tlb canonical_ic)
    Hreflect Hcoherent Hrange Hcanonical Hcanonical_bus.
  - match goal with
    | Hdecoded : (if ?is_auipc then _ else _) = _ |- _ =>
        destruct is_auipc; discriminate Hdecoded
    end.
  - match goal with
    | Hfetch : fetch_instr_using translate_addr_direct _ _ ?fetch_txns
        (FetchOk _ _ (Some (I_Load _ _ _ _ _)) ?tlb ?ic),
      Hload : load_scalar_using translate_addr_direct _ _ _ _ ?tlb _ _
        ?data_txns (LoadOk ?bytes ?data_tlb) |- _ =>
        exists fetch_txns, data_txns, tlb, ic, bytes, data_tlb;
        repeat split; first [assumption | reflexivity]
    end.
Qed.
