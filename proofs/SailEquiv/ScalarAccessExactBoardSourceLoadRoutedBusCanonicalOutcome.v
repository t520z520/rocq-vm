(** Exact-board specialization of the routed LOAD canonical-data theorem.
    A request-aperture premise on the actual event trace makes the router's
    successful LOAD responses and state frame canonical RAM behavior. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Platform Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart Decode FloatOps Ast Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary ScalarAccessSourceFetchReadPrefix
  ScalarAccessSourceReadRangesReadOnly ScalarAccessSourceLoadRoutedBusCanonicalOutcome
  ScalarAccessExactBoardBareFetchRouteReflection ScalarAccessBoardRamRouteLoadPrefixInversion.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_load_chunk_txns_are_reads cfg cs priv sbuf tlb va w txns outcome :
  load_chunk_using translate_addr_direct cfg cs priv sbuf tlb va w txns outcome ->
  Forall ScalarAccessSourceFetchReadPrefix.ram_load_transaction txns.
Proof.
  inversion 1; subst; try (apply Forall_app; split; [|repeat constructor]);
    eapply scalar_source_translation_only_loads; eassumption.
Qed.

Local Lemma scalar_load_chunks_txns_are_reads cfg cs priv sbuf tlb chunks txns outcome :
  load_chunks_using translate_addr_direct cfg cs priv sbuf tlb chunks txns outcome ->
  Forall ScalarAccessSourceFetchReadPrefix.ram_load_transaction txns.
Proof.
  induction 1.
  - constructor.
  - eapply scalar_load_chunk_txns_are_reads; eassumption.
  - apply Forall_app. split; [eapply scalar_load_chunk_txns_are_reads; eassumption|assumption].
Qed.

Local Lemma scalar_load_using_txns_are_reads cfg cs priv sbuf tlb va w txns outcome :
  load_scalar_using translate_addr_direct cfg cs priv sbuf tlb va w txns outcome ->
  Forall ScalarAccessSourceFetchReadPrefix.ram_load_transaction txns.
Proof.
  unfold load_scalar_using.
  destruct (cfg_sail_scalar_access cfg && negb (is_aligned va w))%bool.
  - eapply scalar_read_ranges_direct_trace_loads.
  - eapply scalar_load_chunks_txns_are_reads.
Qed.

Local Lemma scalar_load_range_reads_pair txns :
  Forall ScalarAccessSourceFetchReadPrefix.ram_load_transaction txns ->
  Forall (fun txn => req_in_range 0x80000000 0x80000000 (fst txn) = true) txns ->
  Forall (fun txn =>
    ScalarAccessSourceFetchReadPrefix.ram_load_transaction txn /\
    req_in_range 0x80000000 0x80000000 (fst txn) = true) txns.
Proof.
  intros Hloads Hrange. revert Hrange.
  induction Hloads; intros Hrange; inversion Hrange; subst; constructor; auto.
Qed.

Section ExactBoardLoadCanonical.
Context `{FloatOps}.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition route := bus_route_step board (MasterHart 0%nat).
Local Definition ram_bus := ram_bus_step 0x80000000 0x80000000.

Theorem scalar_exact_board_source_load_routed_bus_matches_canonical_data
    (irqs : IrqLines) (mtime : word64) (h : HartState) (sys sys' : SysState)
    (canonical_fetch_txns canonical_data_txns event_txns : list BusTxn)
    (raw : word32) (w : AccessWidth) (signed : bool) (rd rs : reg_id)
    (imm : word64) (canonical_tlb : TlbState) (canonical_ic : ICacheState)
    (canonical_bytes : list byte) (canonical_data_tlb : TlbState)
    (boundary : HartState) :
  hart_priv h = PrivM ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) PrivM AccFetch) = false ->
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains 0x80000000 0x80000000 pa W2 = true) ->
  Forall (fun txn => req_in_range 0x80000000 0x80000000 (fst txn) = true) event_txns ->
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) ->
  fetch_instr_direct cfg h canonical_fetch_txns
    (FetchOk 4 raw (Some (I_Load w signed rd rs imm)) canonical_tlb canonical_ic) ->
  bus_txns_step ram_bus canonical_fetch_txns (sys_ram sys) (sys_ram sys) ->
  load_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) (hart_sbuf h)
    canonical_tlb (bv_add (read_xreg h rs) imm) w canonical_data_txns
    (LoadOk canonical_bytes canonical_data_tlb) ->
  bus_txns_step ram_bus canonical_data_txns (sys_ram sys) (sys_ram sys) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HRetired, HBus event_txns) boundary ->
  bus_txns_step route event_txns sys sys' ->
  exists fetch_txns data_txns actual_ic,
    fetch_instr_direct cfg h fetch_txns
      (FetchOk 4 raw (Some (I_Load w signed rd rs imm)) canonical_tlb actual_ic) /\
    load_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) (hart_sbuf h)
      canonical_tlb (bv_add (read_xreg h rs) imm) w data_txns
      (LoadOk canonical_bytes canonical_data_tlb) /\
    event_txns = fetch_txns ++ data_txns /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    data_txns = canonical_data_txns /\
    bus_txns_step ram_bus data_txns (sys_ram sys) (sys_ram sys) /\
    sys' = sys /\
    boundary = retire_to
      (write_xreg (set_icache (set_tlb h canonical_data_tlb) actual_ic) rd
        (if signed then le_bytes_to_sext64 w canonical_bytes
                   else le_bytes_to_word64 canonical_bytes))
      (bv_add_Z (hart_pc h) 4).
Proof.
  intros Hpriv Hbare Hpma_range Hevent_range Hcoherent Hfetch_canonical
    Hfetch_canonical_bus Hload_canonical Hdata_canonical_bus Hstep Hroute_event.
  assert (Hfetch_reflect : forall fetch_txns result s1,
      fetch_instr_direct cfg h fetch_txns result ->
      bus_txns_step route fetch_txns sys s1 ->
      bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\ s1 = sys).
  { intros fetch_txns result s1 Hfetch Hroute.
    exact (scalar_exact_board_bare_fetch_route_reflect 0x80000000 cfg h
      fetch_txns result sys s1 ltac:(lia) Hpma_range Hpriv Hbare Hfetch Hroute). }
  assert (Hdata_reflect : forall fetch_txns data_txns bytes data_tlb,
      event_txns = fetch_txns ++ data_txns ->
      load_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h)
        (hart_sbuf h) canonical_tlb (bv_add (read_xreg h rs) imm) w data_txns
        (LoadOk bytes data_tlb) ->
      bus_txns_step route data_txns sys sys' ->
      exists ram1, bus_txns_step ram_bus data_txns (sys_ram sys) ram1 /\ sys' = sys).
  { intros fetch_txns data_txns bytes data_tlb Hevent Hload Hroute.
    assert (Hrange_data : Forall
        (fun txn => req_in_range 0x80000000 0x80000000 (fst txn) = true) data_txns).
    { rewrite Hevent in Hevent_range.
      apply Forall_app in Hevent_range as [_ Hdata]. exact Hdata. }
    pose proof (scalar_load_using_txns_are_reads cfg (hart_csr h) (hart_priv h)
      (hart_sbuf h) canonical_tlb (bv_add (read_xreg h rs) imm) w data_txns
      (LoadOk bytes data_tlb) Hload) as Hloads.
    pose proof (scalar_load_range_reads_pair data_txns Hloads Hrange_data) as Htyped.
    destruct (scalar_exact_board_routed_load_prefix_frame 0x80000000 sys sys'
      data_txns ltac:(lia) Htyped Hroute) as [Hframe Hram].
    exists (sys_ram sys). split; [exact Hram|exact Hframe]. }
  destruct (scalar_source_load_routed_bus_step_matches_canonical_data
      cfg irqs mtime 0x80000000 0x80000000 h (sys_ram sys) route sys sys'
      canonical_fetch_txns canonical_data_txns event_txns raw w signed rd rs imm
      canonical_tlb canonical_ic canonical_bytes canonical_data_tlb boundary
      Hpma_range Hfetch_reflect Hdata_reflect Hcoherent Hfetch_canonical
      Hfetch_canonical_bus Hload_canonical Hdata_canonical_bus Hstep Hroute_event)
    as (fetch_txns & data_txns & actual_ic & Hfetch & Hload & Hevent & Hfetch_bus & Hdata_eq &
        Hdata_bus & Hsys & Hboundary).
  exists fetch_txns, data_txns, actual_ic. repeat split; assumption.
Qed.

End ExactBoardLoadCanonical.
