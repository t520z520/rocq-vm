(** Recover the independently routed C.ADDI endpoint from its canonical
    successful compressed fetch.  The generic fetch classifier supplies
    equality of the actual routed fetch observation with the canonical one;
    the C.ADDI decode certificate then fixes the register-write endpoint. *)
From Stdlib Require Import List ZArith Program.Equality.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Platform Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart Decode FloatOps Ast Sv39 IntArith.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary
  SailBridge ScalarAccessSourceRoutedFetchClassifier RvcDecode RvcAddiComposition
  RvcEquiv_AluMacro ScalarAccessBoardDispatchRvcAluCoverage
  ScalarAccessBoardDispatchRvcWrite DecodedBaseALU.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_source_c_addi_routed_bus_step_classified
    `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    (base size : Z) (h : HartState) (ram : RamState)
    {S : Type} (route : BusSlaveRel S) (start finish : S)
    (canonical_txns event_txns : list BusTxn) (raw : word16)
    (imm : bv 6) (rd : reg_id) (canonical_tlb : TlbState)
    (canonical_ic : ICacheState) (boundary : HartState) :
  rvc_ci_fields raw imm rd ->
  ST.Regidx rd <> ST.Regidx rvc_x0 ->
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains base size pa W2 = true) ->
  (forall txns result s1,
    fetch_instr_direct cfg h txns result ->
    bus_txns_step route txns start s1 ->
    bus_txns_step (ram_bus_step base size) txns ram ram /\ s1 = start) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  fetch_instr_direct cfg h canonical_txns
    (FetchOk 2 (zext32 raw)
      (Some (vm_rvc_body (RvcBaseALU
        (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd)) rd))
      canonical_tlb canonical_ic) ->
  bus_txns_step (ram_bus_step base size) canonical_txns ram ram ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HRetired, HBus event_txns) boundary ->
  bus_txns_step route event_txns start finish ->
  exists actual_ic,
    fetch_instr_direct cfg h event_txns
      (FetchOk 2 (zext32 raw)
        (Some (vm_rvc_body (RvcBaseALU
          (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd)) rd))
        canonical_tlb actual_ic) /\
    bus_txns_step (ram_bus_step base size) event_txns ram ram /\
    finish = start /\
    boundary = retire_rvc_body h
      (RvcBaseALU (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd))
      rd canonical_tlb actual_ic.
Proof.
  intros Hfields Hrd Hrange Hreflect Hcoherent Hcanonical Hcanonical_bus
    Hstep Hbus_event.
  pose proof (scalar_rvc_c_addi_encoding raw imm rd Hfields Hrd) as Hencoding.
  destruct Hencoding as [Hcompressed Hdecode _ _].
  dependent destruction Hstep; try congruence.
  all: match type of Hcanonical with
    | fetch_instr_direct _ _ _ ?fetch =>
        scalar_source_classify_by_fetch cfg h base size ram canonical_txns fetch
          Hreflect Hcoherent Hrange Hcanonical Hcanonical_bus
  end.
  all: try solve [
    match goal with
    | Hdecoded : (if ?is_auipc then _ else _) = _ |- _ =>
        destruct is_auipc; discriminate Hdecoded
    end ].
  all: match goal with
    | Hdecoded : _ = _ |- _ => inversion Hdecoded; subst; clear Hdecoded
  end.
  all: match goal with
    | H : (exists _, _) \/ _ |- _ =>
        let rec classify candidate :=
          lazymatch type of candidate with
          | _ \/ _ => destruct candidate as [candidate | candidate]; classify candidate
          | exists _, _ => destruct candidate as [? candidate]; classify candidate
          | _ /\ _ =>
              let Hdecoded := fresh "Hdecoded" in
              destruct candidate as [Hdecoded ->];
              inversion Hdecoded; subst; clear Hdecoded
          end in classify H
  end.
  all: eexists; repeat split; first [eassumption | reflexivity].
Qed.
