(** * Classify an actual routed source branch and upper-immediate steps from its canonical fetch *)
From Stdlib Require Import List ZArith Program.Equality.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Platform Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart Decode FloatOps Ast Sv39 IntArith.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary
  ScalarAccessSourceRoutedFetchClassifier.

Import ListNotations.

Theorem scalar_source_branch_routed_bus_step_classified
    `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    (base size : Z) (h : HartState) (ram : RamState)
    {S : Type} (route : BusSlaveRel S) (start finish : S)
    (canonical_txns event_txns : list BusTxn) (len : Z) (raw : word32)
    (op : BranchOp) (rs1 rs2 : reg_id) (imm : word64)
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
    (FetchOk len raw (Some (I_Branch op rs1 rs2 imm)) canonical_tlb canonical_ic) ->
  bus_txns_step (ram_bus_step base size) canonical_txns ram ram ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HRetired, HBus event_txns) boundary ->
  bus_txns_step route event_txns start finish ->
  exists actual_ic,
    fetch_instr_direct cfg h event_txns
      (FetchOk len raw (Some (I_Branch op rs1 rs2 imm)) canonical_tlb actual_ic) /\
    bus_txns_step (ram_bus_step base size) event_txns ram ram /\ finish = start /\
    boundary = retire_to (set_icache (set_tlb h canonical_tlb) actual_ic)
      (if eval_branch op (read_xreg h rs1) (read_xreg h rs2)
       then bv_add (hart_pc h) imm else bv_add_Z (hart_pc h) len).
Proof.
  intros Hrange Hreflect Hcoherent Hcanonical Hcanonical_bus Hstep Hbus_event.
  dependent destruction Hstep; try congruence.
  all: scalar_source_classify_by_fetch cfg h base size ram canonical_txns
    (FetchOk len raw (Some (I_Branch op rs1 rs2 imm)) canonical_tlb canonical_ic)
    Hreflect Hcoherent Hrange Hcanonical Hcanonical_bus.
  - match goal with
    | Hdecoded : (if ?is_auipc then _ else _) = _ |- _ =>
        destruct is_auipc; discriminate Hdecoded
    end.
  - match goal with
    | Hfetch : fetch_instr_using translate_addr_direct _ _ _
        (FetchOk _ _ (Some (I_Branch _ _ _ _)) _ ?ic) |- _ =>
        exists ic; repeat split; first [assumption | reflexivity]
    end.
Qed.

Theorem scalar_source_upper_routed_bus_step_classified
    `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    (base size : Z) (h : HartState) (ram : RamState)
    {S : Type} (route : BusSlaveRel S) (start finish : S)
    (canonical_txns event_txns : list BusTxn) (len : Z) (raw : word32)
    (rd : reg_id) (imm : word64) (pc_relative : bool)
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
    (FetchOk len raw (Some (if pc_relative then I_AUIPC rd imm else I_LUI rd imm)) canonical_tlb canonical_ic) ->
  bus_txns_step (ram_bus_step base size) canonical_txns ram ram ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HRetired, HBus event_txns) boundary ->
  bus_txns_step route event_txns start finish ->
  exists actual_ic,
    fetch_instr_direct cfg h event_txns
      (FetchOk len raw (Some (if pc_relative then I_AUIPC rd imm else I_LUI rd imm)) canonical_tlb actual_ic) /\
    bus_txns_step (ram_bus_step base size) event_txns ram ram /\ finish = start /\
    boundary = retire_to
      (write_xreg (set_icache (set_tlb h canonical_tlb) actual_ic) rd
        (if pc_relative then bv_add (hart_pc h) imm else imm))
      (bv_add_Z (hart_pc h) len).
Proof.
  intros Hrange Hreflect Hcoherent Hcanonical Hcanonical_bus Hstep Hbus_event.
  destruct pc_relative.
  all: dependent destruction Hstep; try congruence.
  all: first
    [ scalar_source_classify_by_fetch cfg h base size ram canonical_txns
        (FetchOk len raw (Some (I_AUIPC rd imm)) canonical_tlb canonical_ic)
        Hreflect Hcoherent Hrange Hcanonical Hcanonical_bus
    | scalar_source_classify_by_fetch cfg h base size ram canonical_txns
        (FetchOk len raw (Some (I_LUI rd imm)) canonical_tlb canonical_ic)
        Hreflect Hcoherent Hrange Hcanonical Hcanonical_bus ].
  all: match goal with
    | Hdecoded : (if ?is_auipc then _ else _) = _ |- _ =>
        destruct is_auipc; inversion Hdecoded; subst; clear Hdecoded
    end.
  all: match goal with
    | Hfetch : fetch_instr_using translate_addr_direct _ _ _
        (FetchOk _ _ (Some _) _ ?ic) |- _ =>
        exists ic; repeat split; first [assumption | reflexivity]
    end.
Qed.
