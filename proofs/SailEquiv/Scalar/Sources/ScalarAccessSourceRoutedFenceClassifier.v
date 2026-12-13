(** Recover the exact handwritten fence endpoint from its served fetch. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Platform Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart Decode FloatOps Ast Sv39.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary
  ScalarAccessSourceRoutedFetchClassifier.
Open Scope Z_scope.

Theorem scalar_source_fence_routed_bus_step_classified
    `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    (base size : Z) (h : HartState) (ram : RamState)
    {S : Type} (route : BusSlaveRel S) (start finish : S)
    (canonical_txns event_txns : list BusTxn) (len : Z) (raw : word32)
    (ins : Instr) (flush_icache : bool)
    (canonical_tlb : TlbState) (canonical_ic : ICacheState)
    (boundary : HartState) :
  (if flush_icache then ins = I_FenceI
   else exists fm pred succ, ins = I_Fence fm pred succ) ->
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains base size pa W2 = true) ->
  (forall txns result s1,
    fetch_instr_direct cfg h txns result ->
    bus_txns_step route txns start s1 ->
    bus_txns_step (ram_bus_step base size) txns ram ram /\ s1 = start) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  fetch_instr_direct cfg h canonical_txns
    (FetchOk len raw (Some ins) canonical_tlb canonical_ic) ->
  bus_txns_step (ram_bus_step base size) canonical_txns ram ram ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HRetired, HBus event_txns) boundary ->
  bus_txns_step route event_txns start finish ->
  exists actual_ic,
    fetch_instr_direct cfg h event_txns
      (FetchOk len raw (Some ins) canonical_tlb actual_ic) /\
    bus_txns_step (ram_bus_step base size) event_txns ram ram /\ finish = start /\
    boundary = retire_to
      (set_icache (set_tlb h canonical_tlb) (if flush_icache then ∅ else actual_ic))
      (bv_add_Z (hart_pc h) len).
Proof.
  intros Hfence Hrange Hreflect Hcoherent Hcanonical Hcanonical_bus Hstep Hbus_event.
  destruct flush_icache; simpl in Hfence;
    [subst ins | destruct Hfence as (fm & pred & succ & ->)].
  all: inversion Hstep; subst; try congruence.
  all: first
    [ scalar_source_classify_by_fetch cfg h base size ram canonical_txns
        (FetchOk len raw (Some I_FenceI) canonical_tlb canonical_ic)
        Hreflect Hcoherent Hrange Hcanonical Hcanonical_bus
    | scalar_source_classify_by_fetch cfg h base size ram canonical_txns
        (FetchOk len raw (Some (I_Fence fm pred succ)) canonical_tlb canonical_ic)
        Hreflect Hcoherent Hrange Hcanonical Hcanonical_bus ].
  all: try solve [
    match goal with
    | Hdecoded : (if ?is_auipc then _ else _) = _ |- _ =>
        destruct is_auipc; discriminate Hdecoded
    end ].
  all: match goal with
    | Hfetch : fetch_instr_using translate_addr_direct _ _ _
        (FetchOk _ _ (Some _) _ ?ic) |- _ =>
        exists ic; repeat split; first [assumption | reflexivity]
    end.
Qed.
