(** * Labelled source floating-point load fault with routed transactions *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome RamChunks ScalarAccessFpLoadExecution.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_source_fp_load_fault_from_served_data {B} `{FloatOps}
    cfg irqs mtime (route : BusSlaveRel B)
    h b fetched before_drains final
    fmt rs rd imm raw tlb1 ic1 tlb2 fetch_txns data_txns exc fva :
  let w := scalar_fp_access_width fmt in
  let va := bv_add (read_xreg h rs) imm in
  let trapped := apply_trap (set_icache (set_tlb h tlb2) ic1)
    false (exception_code exc) fva in
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_sbuf h = [] ->
  fp_enabled (hart_csr h) = true ->
  fetch_instr_using translate_addr_direct cfg h fetch_txns
    (FetchOk 4 raw (Some (I_FLoad fmt rd rs imm)) tlb1 ic1) ->
  load_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) [] tlb1
    va w data_txns (LoadFault exc fva tlb2) ->
  bus_txns_step route fetch_txns b fetched ->
  bus_txns_step route data_txns fetched before_drains ->
  bus_txns_step route (scalar_drain_txns (hart_sbuf trapped)) before_drains final ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime route
    h b (mkHartMacroObservation (HTrap false (exception_code exc) fva)
      ((fetch_txns ++ data_txns) ++ scalar_drain_txns (hart_sbuf trapped)))
    (set_sbuf trapped []) final.
Proof.
  intros w va trapped Hwait Hpending Hempty Hfp Hfetch Hload
    Hfetch_bus Hdata_bus Hdrain.
  assert (Hsource_load : load_scalar_using translate_addr_direct cfg
    (hart_csr h) (hart_priv h) (hart_sbuf h) tlb1 va w data_txns
    (LoadFault exc fva tlb2)) by now rewrite Hempty.
  assert (Hevent_bus : bus_txns_step route (fetch_txns ++ data_txns) b before_drains)
    by (eapply bus_txns_step_append; eassumption).
  eapply LabeledMacro with
    (event := HBus (fetch_txns ++ data_txns)) (h1 := trapped) (b1 := before_drains).
  - exact Hempty.
  - apply LabeledBoundaryBus. eapply StepUsing_FP_LoadFault; eassumption.
  - exact Hevent_bus.
  - exact Hdrain.
Qed.
