(** Recover the successful direct LOAD from the independently routed event
    on the exact board, including its fetch, data transactions and cache. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Platform Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart Decode FloatOps Ast Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary
  ScalarAccessBoardRamRouteAccessInversion
  ScalarAccessSourceLoadRoutedBusStepClassifier
  ScalarAccessSourceFetchObservationDeterminism ScalarAccessSourceLoadDeterminism.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition route := bus_route_step board (MasterHart 0%nat).
Local Definition ram_bus := ram_bus_step 0x80000000 0x80000000.

Theorem scalar_exact_board_load_routed_aperture_classified
    `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    (h : HartState) (sys sysbody : SysState)
    (canonical_txns event_txns : list BusTxn) (raw : word32)
    (w : AccessWidth) (signed : bool) (rd rs : reg_id) (imm : word64)
    (tlb : TlbState) (canonical_ic : ICacheState) (boundary : HartState) :
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains 0x80000000 0x80000000 pa W2 = true) ->
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) ->
  fetch_instr_direct cfg h canonical_txns
    (FetchOk 4 raw (Some (I_Load w signed rd rs imm)) tlb canonical_ic) ->
  bus_txns_step ram_bus canonical_txns (sys_ram sys) (sys_ram sys) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HRetired, HBus event_txns) boundary ->
  Forall (fun txn => req_in_range 0x80000000 0x80000000
    (fst txn) = true) event_txns ->
  bus_txns_step route event_txns sys sysbody ->
  exists fetch_txns data_txns actual_ic bytes data_tlb,
    fetch_instr_direct cfg h fetch_txns
      (FetchOk 4 raw (Some (I_Load w signed rd rs imm)) tlb actual_ic) /\
    load_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h)
      (hart_sbuf h) tlb (bv_add (read_xreg h rs) imm) w
      data_txns (LoadOk bytes data_tlb) /\
    event_txns = (fetch_txns ++ data_txns)%list /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus data_txns (sys_ram sys) (sys_ram sys) /\
    sys_ram sysbody = sys_ram sys /\
    boundary = retire_to
      (write_xreg (set_icache (set_tlb h data_tlb) actual_ic) rd
        (if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes))
      (bv_add_Z (hart_pc h) 4).
Proof.
  intros Hrange Hcoherent Hcanonical Hcanonical_bus Hstep Haperture Hroute.
  destruct (scalar_exact_board_ram_routed_access_trace_inverts
    0x80000000 sys sysbody event_txns ltac:(lia) Haperture Hroute)
    as (rambody & Hram_event & Hbody).
  assert (Hreflect : forall txns result ram',
      fetch_instr_direct cfg h txns result ->
      bus_txns_step ram_bus txns (sys_ram sys) ram' ->
      bus_txns_step ram_bus txns (sys_ram sys) (sys_ram sys) /\ ram' = sys_ram sys).
  { intros txns result ram' Hfetch Hbus.
    pose proof (scalar_source_fetch_ram_preserved cfg h
      0x80000000 0x80000000 txns result (sys_ram sys) ram' Hfetch Hbus) as Heq.
    rewrite Heq in Hbus. exact (conj Hbus Heq). }
  destruct (scalar_source_load_routed_bus_step_classified cfg irqs mtime
    0x80000000 0x80000000 h (sys_ram sys) ram_bus (sys_ram sys) rambody
    canonical_txns event_txns raw w signed rd rs imm tlb canonical_ic boundary
    Hrange Hreflect Hcoherent Hcanonical Hcanonical_bus Hstep Hram_event)
    as (fetch_txns & data_txns & actual_tlb & actual_ic & bytes & data_tlb
      & Hfetch & Hload & Hevent & Hfetch_bus & Htlb & Hdata_bus & Hboundary).
  subst actual_tlb.
  pose proof (scalar_direct_load_ram_preserves 0x80000000 0x80000000 cfg
    (hart_csr h) (hart_priv h) (hart_sbuf h) tlb (bv_add (read_xreg h rs) imm)
    w data_txns (LoadOk bytes data_tlb) (sys_ram sys) rambody Hload Hdata_bus)
    as Hram.
  rewrite Hram in Hbody, Hdata_bus.
  exists fetch_txns, data_txns, actual_ic, bytes, data_tlb.
  repeat apply conj; assumption.
Qed.
