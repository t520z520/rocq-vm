(** Exact-aperture specialization of routed source STORE retirement.

    The route trace is required to stay in RAM.  Fetch reflection then pins
    the instruction-fetch prefix to the unchanged initial system, and routed
    RAM inversion identifies the STORE suffix with the canonical direct-RAM
    suffix, including its final RAM contents.
*)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Platform Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart Decode FloatOps Sv39 CSR Ast.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ICacheBoundary
  ScalarAccessBoardSourceFetchTotal
  ScalarAccessBoardRamRouteAccessInversion
  ScalarAccessExactBoardBareFetchRouteReflection
  ScalarAccessSourceStoreRoutedBusCanonicalOutcome.

Open Scope Z_scope.

Section ExactBoardRoutedStore.
Context `{FloatOps}.

Local Definition store_board := sail_rva20s64_board_config 0x80000000.
Local Definition store_cfg := board_to_platform_cfg store_board 0%nat.
Local Definition store_route := bus_route_step store_board (MasterHart 0%nat).
Local Definition store_ram_bus :=
  ram_bus_step (vb_ram_base store_board) (vb_ram_size store_board).

Theorem scalar_exact_board_store_routed_aperture_canonical_outcome
    (irqs : IrqLines) (mtime : word64) (sys sys' : SysState)
    (h : HartState) (event_txns canonical_fetch_txns canonical_data_txns : list BusTxn)
    (raw : word32) (w : AccessWidth) (rs1 rs2 : reg_id) (imm : word64)
    (canonical_tlb : TlbState) (canonical_ic : ICacheState)
    (canonical_sbuf : list StoreBufEntry) (canonical_data_tlb : TlbState)
    (canonical_ram : RamState) (boundary : HartState) :
  hart_priv h = PrivM ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) PrivM AccFetch) = false ->
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) ->
  fetch_instr_direct store_cfg h canonical_fetch_txns
    (FetchOk 4 raw (Some (I_Store w rs1 rs2 imm)) canonical_tlb canonical_ic) ->
  bus_txns_step store_ram_bus canonical_fetch_txns (sys_ram sys) (sys_ram sys) ->
  store_scalar_using translate_addr_direct store_cfg (hart_csr h) (hart_priv h)
    (hart_sbuf h) canonical_tlb (bv_add (read_xreg h rs1) imm) w
    (word_to_le_bytes w (read_xreg h rs2)) canonical_data_txns
    (StoreOk canonical_sbuf canonical_data_tlb) ->
  bus_txns_step store_ram_bus canonical_data_txns (sys_ram sys) canonical_ram ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) store_cfg irqs mtime h
    (HRetired, HBus event_txns) boundary ->
  bus_txns_step store_route event_txns sys sys' ->
  Forall (fun txn => req_in_range
    (vb_ram_base store_board) (vb_ram_size store_board) (fst txn) = true) event_txns ->
  exists fetch_txns data_txns actual_ic,
    fetch_instr_direct store_cfg h fetch_txns
      (FetchOk 4 raw (Some (I_Store w rs1 rs2 imm)) canonical_tlb actual_ic) /\
    store_scalar_using translate_addr_direct store_cfg (hart_csr h) (hart_priv h)
      (hart_sbuf h) canonical_tlb (bv_add (read_xreg h rs1) imm) w
      (word_to_le_bytes w (read_xreg h rs2)) data_txns
      (StoreOk canonical_sbuf canonical_data_tlb) /\
    event_txns = fetch_txns ++ data_txns /\
    bus_txns_step store_ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    data_txns = canonical_data_txns /\
    bus_txns_step store_ram_bus data_txns (sys_ram sys) canonical_ram /\
    boundary = retire_to
      (set_sbuf (set_icache (set_tlb h canonical_data_tlb) actual_ic) canonical_sbuf)
      (bv_add_Z (hart_pc h) 4) /\
    sys_ram sys' = canonical_ram.
Proof.
  intros Hpriv Hbare Hcoherent Hfetch Hfetch_bus Hstore Hstore_bus
    Hstep Hroute Hrequests.
  assert (Hpma_range : forall pa,
      pma_check_access store_cfg pa W2 AccFetch false false <> None ->
      range_contains 0x80000000 0x80000000 pa W2 = true).
  { intros pa Hallow.
    exact (proj1 (scalar_sail_board_fetch_pma_allows_iff_range
      0x80000000 0 pa W2 ltac:(lia)) Hallow). }
  assert (Hfetch_reflect : forall fetch_txns result middle,
      fetch_instr_direct store_cfg h fetch_txns result ->
      bus_txns_step store_route fetch_txns sys middle ->
      bus_txns_step store_ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
      middle = sys).
  { intros fetch_txns result middle Hfetch' Hroute'.
    exact (scalar_exact_board_bare_fetch_route_reflect
      0x80000000 store_cfg h fetch_txns result sys middle ltac:(lia)
      Hpma_range Hpriv Hbare Hfetch' Hroute'). }
  assert (Hdata_reflect : forall fetch_txns data_txns,
      event_txns = fetch_txns ++ data_txns ->
      bus_txns_step store_route data_txns sys sys' ->
      exists ram',
        bus_txns_step store_ram_bus data_txns (sys_ram sys) ram' /\
        sys_ram sys' = ram').
  { intros fetch_txns data_txns Hevent Hroute_data.
    assert (Hdata_requests : Forall (fun txn => req_in_range
        (vb_ram_base store_board) (vb_ram_size store_board) (fst txn) = true)
        data_txns).
    { rewrite Hevent in Hrequests. apply Forall_app in Hrequests.
      destruct Hrequests as [_ Hdata]. exact Hdata. }
    exact (scalar_exact_board_ram_routed_access_trace_inverts
      0x80000000 sys sys' data_txns ltac:(lia) Hdata_requests Hroute_data). }
  destruct (scalar_source_store_routed_bus_step_matches_canonical_data
      store_cfg irqs mtime 0x80000000 0x80000000 h (sys_ram sys)
      store_route sys sys' canonical_fetch_txns canonical_data_txns event_txns
      raw w rs1 rs2 imm canonical_tlb canonical_ic canonical_sbuf
      canonical_data_tlb canonical_ram boundary (fun ram => sys_ram sys' = ram)
      Hpma_range Hfetch_reflect Hdata_reflect Hcoherent Hfetch Hfetch_bus
      Hstore Hstore_bus Hstep Hroute)
    as (fetch_txns & data_txns & actual_ic & Hfetch' & Hstore' & Hevent & Hactual_fetch_bus &
        Hdata_eq & Hdata_bus & Hram_final & Hboundary).
  exists fetch_txns, data_txns, actual_ic. repeat split; assumption.
Qed.

End ExactBoardRoutedStore.
