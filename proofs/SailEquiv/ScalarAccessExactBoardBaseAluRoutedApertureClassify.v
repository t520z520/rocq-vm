(** Exact-board routed aperture classification for a generated BaseALU source
    event.  The actual router trace supplies the aperture; fetch coherence
    matches its observed fetch and TLB to an independently supplied canonical
    RAM fetch. *)
From Stdlib Require Import List ZArith Lia.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart Decode FloatOps Ast Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ICacheBoundary
  DecodedBaseALU
  ScalarAccessBoardRamRouteAccessInversion
  ScalarAccessSourceBaseAluRoutedBusStepClassifier
  ScalarAccessSourceFetchObservationDeterminism.

Import ListNotations.
Open Scope Z_scope.

Local Definition basealu_aperture_board := sail_rva20s64_board_config 0x80000000.
Local Definition basealu_aperture_route :=
  bus_route_step basealu_aperture_board (MasterHart 0%nat).
Local Definition basealu_aperture_ram_bus := ram_bus_step 0x80000000 0x80000000.

Section BaseAluRoutedApertureClassify.
Context `{FloatOps}.

Local Lemma scalar_basealu_aperture_fetch_reflection cfg h ram txns result s1 :
  fetch_instr_direct cfg h txns result ->
  bus_txns_step basealu_aperture_ram_bus txns ram s1 ->
  bus_txns_step basealu_aperture_ram_bus txns ram ram /\ s1 = ram.
Proof.
  intros Hfetch Hbus.
  pose proof (scalar_source_fetch_ram_preserved cfg h
    0x80000000 0x80000000 txns result ram s1 Hfetch Hbus) as Hsame.
  rewrite Hsame in Hbus. exact (conj Hbus Hsame).
Qed.

Theorem scalar_exact_board_basealu_routed_aperture_classified
    (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    (h : HartState) (sys sysbody : SysState)
    (canonical_txns event_txns : list BusTxn) (raw : word32)
    (c : BaseALU) (rd : reg_id) (tlb : TlbState)
    (canonical_ic : ICacheState) (boundary : HartState) :
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains 0x80000000 0x80000000 pa W2 = true) ->
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) ->
  hart_sbuf h = [] ->
  fetch_instr_direct cfg h canonical_txns
    (FetchOk 4 raw (Some (vm_base_alu c rd)) tlb canonical_ic) ->
  bus_txns_step basealu_aperture_ram_bus canonical_txns (sys_ram sys) (sys_ram sys) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HRetired, HBus event_txns) boundary ->
  Forall (fun txn => req_in_range 0x80000000 0x80000000 (fst txn) = true)
    event_txns ->
  bus_txns_step basealu_aperture_route event_txns sys sysbody ->
  exists actual_ic,
    fetch_instr_direct cfg h event_txns
      (FetchOk 4 raw (Some (vm_base_alu c rd)) tlb actual_ic) /\
    bus_txns_step basealu_aperture_ram_bus event_txns (sys_ram sys) (sys_ram sys) /\
    boundary = retire_base_alu h c rd tlb actual_ic 4.
Proof.
  intros Hrange Hcoherent Hempty Hcanonical Hcanonical_bus Hstep Haperture Hroute.
  destruct (scalar_exact_board_ram_routed_access_trace_inverts
    0x80000000 sys sysbody event_txns ltac:(lia) Haperture Hroute)
    as (rambody & Hram_event & _).
  destruct (scalar_source_basealu_routed_bus_step_classified
    cfg irqs mtime 0x80000000 0x80000000 h (sys_ram sys)
    basealu_aperture_ram_bus (sys_ram sys) rambody canonical_txns event_txns raw c rd tlb
    canonical_ic HRetired boundary
    Hrange (scalar_basealu_aperture_fetch_reflection cfg h (sys_ram sys))
    Hcoherent Hempty Hcanonical Hcanonical_bus Hstep Hram_event)
    as (actual_txns & actual_tlb & actual_ic & Hactual_fetch & Hactual_bus &
        Hfinish & Houtcome & Hevent & Hboundary).
  subst event_txns.
  pose proof (scalar_source_coherent_fetch_observation_deterministic
    cfg h 0x80000000 0x80000000 (sys_ram sys)
    actual_txns canonical_txns
    (FetchOk 4 raw (Some (vm_base_alu c rd)) actual_tlb actual_ic)
    (FetchOk 4 raw (Some (vm_base_alu c rd)) tlb canonical_ic)
    (sys_ram sys) (sys_ram sys) Hrange Hcoherent Hactual_fetch Hcanonical
    Hactual_bus Hcanonical_bus) as Hobservation.
  cbn [scalar_source_fetch_observation] in Hobservation.
  inversion Hobservation; subst actual_tlb.
  exists actual_ic. exact (conj Hactual_fetch (conj Hactual_bus Hboundary)).
Qed.

End BaseAluRoutedApertureClassify.
