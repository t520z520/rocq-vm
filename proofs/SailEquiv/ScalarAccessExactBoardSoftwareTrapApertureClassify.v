(** Translated exact-board software-trap classification from a full RAM
    aperture fact on the actual routed event trace.  We first invert the
    exact-board router trace; fetch preservation then supplies the classifier's
    fixed RAM-side reflection callback. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart Decode FloatOps Ast Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ICacheBoundary
  ScalarAccessBoardRamRouteAccessInversion
  ScalarAccessSourceRoutedEbreakClassifier
  ScalarAccessSourceFetchObservationDeterminism.

Open Scope Z_scope.

Local Definition aperture_board := sail_rva20s64_board_config 0x80000000.
Local Definition aperture_route :=
  bus_route_step aperture_board (MasterHart 0%nat).
Local Definition aperture_ram_bus := ram_bus_step 0x80000000 0x80000000.

Section SoftwareTrapApertureClassify.
Context `{FloatOps}.

Local Lemma scalar_aperture_fetch_reflection cfg h ram txns result s1 :
  fetch_instr_direct cfg h txns result ->
  bus_txns_step aperture_ram_bus txns ram s1 ->
  bus_txns_step aperture_ram_bus txns ram ram /\ s1 = ram.
Proof.
  intros Hfetch Hbus.
  pose proof (scalar_source_fetch_ram_preserved cfg h
    0x80000000 0x80000000 txns result ram s1 Hfetch Hbus) as Hsame.
  rewrite Hsame in Hbus. exact (conj Hbus Hsame).
Qed.

Theorem scalar_exact_board_ebreak_routed_aperture_classified
    (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    (h : HartState) (ram : RamState) (sys sysbody : SysState)
    (canonical_txns event_txns : list BusTxn) (len : Z) (raw : word32)
    (tlb : TlbState) (canonical_ic : ICacheState) (boundary : HartState) :
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains 0x80000000 0x80000000 pa W2 = true) ->
  ram = sys_ram sys ->
  icache_byte_matches_ram ram (hart_icache h) ->
  fetch_instr_direct cfg h canonical_txns
    (FetchOk len raw (Some I_EBreak) tlb canonical_ic) ->
  bus_txns_step aperture_ram_bus canonical_txns ram ram ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HTrap false 3 (hart_pc h), HBus event_txns) boundary ->
  Forall (fun txn => req_in_range 0x80000000 0x80000000
    (fst txn) = true) event_txns ->
  bus_txns_step aperture_route event_txns sys sysbody ->
  exists actual_ic,
    fetch_instr_direct cfg h event_txns
      (FetchOk len raw (Some I_EBreak) tlb actual_ic) /\
    bus_txns_step aperture_ram_bus event_txns ram ram /\
    boundary = apply_trap (set_icache (set_tlb h tlb) actual_ic)
      false 3 (hart_pc h).
Proof.
  intros Hrange Hram Hcoherent Hcanonical Hcanonical_bus Hstep Haperture Hroute.
  subst ram.
  destruct (scalar_exact_board_ram_routed_access_trace_inverts
    0x80000000 sys sysbody event_txns ltac:(lia) Haperture Hroute)
    as (rambody & Hram_event & _).
  pose proof (scalar_source_ebreak_routed_bus_step_classified
    cfg irqs mtime 0x80000000 0x80000000 h (sys_ram sys) aperture_ram_bus (sys_ram sys) rambody
    canonical_txns event_txns len raw tlb canonical_ic boundary
    Hrange (scalar_aperture_fetch_reflection cfg h (sys_ram sys))
    Hcoherent Hcanonical Hcanonical_bus Hstep Hram_event)
    as (actual_ic & Hfetch_actual & Hactual_bus & _ & Hboundary).
  exists actual_ic. exact (conj Hfetch_actual (conj Hactual_bus Hboundary)).
Qed.

Theorem scalar_exact_board_ecall_routed_aperture_classified
    (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    (h : HartState) (ram : RamState) (sys sysbody : SysState)
    (canonical_txns event_txns : list BusTxn) (len : Z) (raw : word32)
    (tlb : TlbState) (canonical_ic : ICacheState) (boundary : HartState) :
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains 0x80000000 0x80000000 pa W2 = true) ->
  ram = sys_ram sys ->
  icache_byte_matches_ram ram (hart_icache h) ->
  fetch_instr_direct cfg h canonical_txns
    (FetchOk len raw (Some I_ECall) tlb canonical_ic) ->
  bus_txns_step aperture_ram_bus canonical_txns ram ram ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HTrap false (exception_code (scalar_source_ecall_exception h))
      (Z_to_bv 64 0), HBus event_txns) boundary ->
  Forall (fun txn => req_in_range 0x80000000 0x80000000
    (fst txn) = true) event_txns ->
  bus_txns_step aperture_route event_txns sys sysbody ->
  exists actual_ic,
    fetch_instr_direct cfg h event_txns
      (FetchOk len raw (Some I_ECall) tlb actual_ic) /\
    bus_txns_step aperture_ram_bus event_txns ram ram /\
    boundary = apply_trap (set_icache (set_tlb h tlb) actual_ic)
      false (exception_code (scalar_source_ecall_exception h))
      (Z_to_bv 64 0).
Proof.
  intros Hrange Hram Hcoherent Hcanonical Hcanonical_bus Hstep Haperture Hroute.
  subst ram.
  destruct (scalar_exact_board_ram_routed_access_trace_inverts
    0x80000000 sys sysbody event_txns ltac:(lia) Haperture Hroute)
    as (rambody & Hram_event & _).
  pose proof (scalar_source_ecall_routed_bus_step_classified
    cfg irqs mtime 0x80000000 0x80000000 h (sys_ram sys) aperture_ram_bus (sys_ram sys) rambody
    canonical_txns event_txns len raw tlb canonical_ic boundary
    Hrange (scalar_aperture_fetch_reflection cfg h (sys_ram sys))
    Hcoherent Hcanonical Hcanonical_bus Hstep Hram_event)
    as (actual_ic & Hfetch_actual & Hactual_bus & _ & Hboundary).
  exists actual_ic. exact (conj Hfetch_actual (conj Hactual_bus Hboundary)).
Qed.

End SoftwareTrapApertureClassify.
