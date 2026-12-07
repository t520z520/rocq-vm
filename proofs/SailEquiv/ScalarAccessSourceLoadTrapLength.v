(** * Realize a served LOAD fault at the actual fetch length *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart FloatOps IntArith.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement ClockBridge
  PCBridge StoreBuffer IrqEquivActive IrqEquivTrapBoundary ScalarAccessTrappedMacro.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.

(** Source LOAD faults preserve the empty store buffer while consuming the
    exact fetch and data transaction traces. *)
Theorem scalar_source_load_fault_macro_at_length `{FloatOps}
    cfg translate irqs mtime h (ram ram_final : RamState) (bus : BusSlaveRel RamState)
    w (imm : mword 12) signed (rs1 rd : reg_id) len raw tlb1 ic1 tlb2
    (fetch_bus data_bus : list BusTxn) exc fva :
  let h1 := set_icache (set_tlb h tlb2) ic1 in
  let htrap := apply_trap h1 false (exception_code exc) fva in
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_using translate cfg h fetch_bus
    (FetchOk len raw (Some (I_Load w signed rd rs1 (sext64 imm))) tlb1 ic1) ->
  load_scalar_using translate cfg (hart_csr h) (hart_priv h) (hart_sbuf h) tlb1
    (bv_add (read_xreg h rs1) (sext64 imm)) w
    data_bus
    (LoadFault exc fva tlb2) ->
  bus_txns_step bus (fetch_bus ++ data_bus) ram ram_final ->
  hart_labeled_macro_step translate cfg irqs mtime bus h ram
    (mkHartMacroObservation (HTrap false (exception_code exc) fva) (fetch_bus ++ data_bus))
    htrap ram_final.
Proof.
  intros h1 htrap Hempty Hwait Hpending Hfetch Hload Hbus.
  set (trap_outcome := HTrap false (exception_code exc) fva).
  assert (Hsource_step : hart_step_using translate (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h
      (trap_outcome, HBus (fetch_bus ++ data_bus)) htrap).
  { unfold trap_outcome, htrap, h1.
    eapply StepUsing_LoadFault; eassumption. }
  assert (Hsource_action : hart_labeled_boundary_action translate cfg irqs mtime
      h trap_outcome (HBus (fetch_bus ++ data_bus)) htrap).
  { econstructor. exact Hsource_step. }
  assert (Hsource_macro : hart_labeled_macro_step translate cfg irqs mtime bus h ram
      (mkHartMacroObservation trap_outcome
        (fetch_bus ++ data_bus)) htrap ram_final).
  { assert (Htrap_empty : hart_sbuf htrap = []).
    { unfold htrap. rewrite hart_sbuf_apply_trap. exact Hempty. }
    pose proof (set_sbuf_nil_of_empty htrap Htrap_empty) as Hfinal.
    rewrite <- Hfinal at 1.
    replace (fetch_bus ++ data_bus) with ((fetch_bus ++ data_bus) ++
      map drain_txn (hart_sbuf htrap)) at 1 by (rewrite Htrap_empty, app_nil_r; reflexivity).
    eapply LabeledMacro with (event := HBus (fetch_bus ++ data_bus))
      (h1 := htrap) (b1 := ram_final).
    - exact Hempty.
    - exact Hsource_action.
    - exact Hbus.
    - rewrite Htrap_empty. constructor. }
  exact Hsource_macro.
Qed.
