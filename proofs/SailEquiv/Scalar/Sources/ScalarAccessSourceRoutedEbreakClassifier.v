(** Classify routed source EBREAK/ECALL steps from their canonical successful
    fetch, retaining the actual fetch's cache and the trap endpoint. *)
From Stdlib Require Import List ZArith Program.Equality.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Platform Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart Decode FloatOps Ast Sv39.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary
  ScalarAccessSourceRoutedFetchClassifier.
Import ListNotations.

Theorem scalar_source_ebreak_routed_bus_step_classified
    `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    (base size : Z) (h : HartState) (ram : RamState)
    {S : Type} (route : BusSlaveRel S) (start finish : S)
    (canonical_txns event_txns : list BusTxn) (len : Z) (raw : word32)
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
    (FetchOk len raw (Some I_EBreak) canonical_tlb canonical_ic) ->
  bus_txns_step (ram_bus_step base size) canonical_txns ram ram ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HTrap false 3 (hart_pc h), HBus event_txns)
    boundary ->
  bus_txns_step route event_txns start finish ->
  exists actual_ic,
    fetch_instr_direct cfg h event_txns
      (FetchOk len raw (Some I_EBreak) canonical_tlb actual_ic) /\
    bus_txns_step (ram_bus_step base size) event_txns ram ram /\
    finish = start /\
    boundary = apply_trap (set_icache (set_tlb h canonical_tlb) actual_ic)
      false 3 (hart_pc h).
Proof.
  intros Hrange Hreflect Hcoherent Hcanonical Hcanonical_bus Hstep Hbus_event.
  dependent destruction Hstep; try congruence.
  all: scalar_source_classify_by_fetch cfg h base size ram canonical_txns
    (FetchOk len raw (Some I_EBreak) canonical_tlb canonical_ic)
    Hreflect Hcoherent Hrange Hcanonical Hcanonical_bus.
  all: match goal with
    | Hfetch : fetch_instr_using translate_addr_direct _ _ _
        (FetchOk _ _ (Some I_EBreak) _ ?ic) |- _ =>
        exists ic; repeat split; first [assumption | reflexivity]
  end.
Qed.

Definition scalar_source_ecall_exception (h : HartState) : Exception :=
  match hart_priv h with
  | PrivU => ExcECallU
  | PrivS => ExcECallS
  | PrivM => ExcECallM
  end.

Theorem scalar_source_ecall_routed_bus_step_classified
    `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    (base size : Z) (h : HartState) (ram : RamState)
    {S : Type} (route : BusSlaveRel S) (start finish : S)
    (canonical_txns event_txns : list BusTxn) (len : Z) (raw : word32)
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
    (FetchOk len raw (Some I_ECall) canonical_tlb canonical_ic) ->
  bus_txns_step (ram_bus_step base size) canonical_txns ram ram ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HTrap false (exception_code (scalar_source_ecall_exception h))
      (Z_to_bv 64 0), HBus event_txns) boundary ->
  bus_txns_step route event_txns start finish ->
  exists actual_ic,
    fetch_instr_direct cfg h event_txns
      (FetchOk len raw (Some I_ECall) canonical_tlb actual_ic) /\
    bus_txns_step (ram_bus_step base size) event_txns ram ram /\
    finish = start /\
    boundary = apply_trap (set_icache (set_tlb h canonical_tlb) actual_ic)
      false (exception_code (scalar_source_ecall_exception h))
      (Z_to_bv 64 0).
Proof.
  intros Hrange Hreflect Hcoherent Hcanonical Hcanonical_bus Hstep Hbus_event.
  unfold scalar_source_ecall_exception in Hstep |- *.
  dependent destruction Hstep; try congruence.
  all: scalar_source_classify_by_fetch cfg h base size ram canonical_txns
    (FetchOk len raw (Some I_ECall) canonical_tlb canonical_ic)
    Hreflect Hcoherent Hrange Hcanonical Hcanonical_bus.
  all: try solve [match goal with
    | Hcode : 2%Z = exception_code (match hart_priv ?src with _ => _ end) |- _ =>
        destruct (hart_priv src); discriminate Hcode
    end].
  all: match goal with
    | Hfetch : fetch_instr_using translate_addr_direct _ _ _
        (FetchOk _ _ (Some I_ECall) _ ?ic) |- _ =>
        exists ic; repeat split; first [assumption | reflexivity]
  end.
Qed.
