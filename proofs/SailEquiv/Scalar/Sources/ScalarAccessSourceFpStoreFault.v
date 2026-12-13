(** * Labelled source floating-point store fault with routed transactions *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome RamChunks ScalarAccessFpLoadExecution.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_source_fp_store_fault_from_served_data_at {B} `{FloatOps}
    cfg irqs mtime (route : BusSlaveRel B)
    h b fetched before_drains final
    fmt rs1 src imm raw length tlb1 ic1 tlb2 buffer fetch_txns data_txns exc fva :
  let w := scalar_fp_access_width fmt in
  let va := bv_add (read_xreg h rs1) imm in
  let bytes := word_to_le_bytes w (read_freg h src) in
  let buffered := set_sbuf (set_icache (set_tlb h tlb2) ic1) buffer in
  let trapped := apply_trap buffered false (exception_code exc) fva in
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_sbuf h = [] ->
  fp_enabled (hart_csr h) = true ->
  fetch_instr_using translate_addr_direct cfg h fetch_txns
    (FetchOk length raw (Some (I_FStore fmt rs1 src imm)) tlb1 ic1) ->
  store_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) [] tlb1
    va w bytes data_txns (StoreFault exc fva buffer tlb2) ->
  bus_txns_step route fetch_txns b fetched ->
  bus_txns_step route data_txns fetched before_drains ->
  bus_txns_step route (scalar_drain_txns (hart_sbuf trapped)) before_drains final ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime route
    h b (mkHartMacroObservation (HTrap false (exception_code exc) fva)
      ((fetch_txns ++ data_txns) ++ scalar_drain_txns (hart_sbuf trapped)))
    (set_sbuf trapped []) final.
Proof.
  intros w va bytes buffered trapped Hwait Hpending Hempty Hfp Hfetch Hstore
    Hfetch_bus Hdata_bus Hdrain.
  assert (Hsource_store : store_scalar_using translate_addr_direct cfg
    (hart_csr h) (hart_priv h) (hart_sbuf h) tlb1 va w bytes data_txns
    (StoreFault exc fva buffer tlb2)) by now rewrite Hempty.
  assert (Hevent_bus : bus_txns_step route (fetch_txns ++ data_txns) b before_drains)
    by (eapply bus_txns_step_append; eassumption).
  eapply LabeledMacro with
    (event := HBus (fetch_txns ++ data_txns)) (h1 := trapped) (b1 := before_drains).
  - exact Hempty.
  - apply LabeledBoundaryBus. eapply StepUsing_FP_StoreFault; eassumption.
  - exact Hevent_bus.
  - exact Hdrain.
Qed.

Theorem scalar_source_fp_store_fault_from_served_data {B} `{FloatOps}
    cfg irqs mtime (route : BusSlaveRel B)
    h b fetched before_drains final
    fmt rs1 src imm raw tlb1 ic1 tlb2 buffer fetch_txns data_txns exc fva :
  let w := scalar_fp_access_width fmt in
  let va := bv_add (read_xreg h rs1) imm in
  let bytes := word_to_le_bytes w (read_freg h src) in
  let buffered := set_sbuf (set_icache (set_tlb h tlb2) ic1) buffer in
  let trapped := apply_trap buffered false (exception_code exc) fva in
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_sbuf h = [] ->
  fp_enabled (hart_csr h) = true ->
  fetch_instr_using translate_addr_direct cfg h fetch_txns
    (FetchOk 4 raw (Some (I_FStore fmt rs1 src imm)) tlb1 ic1) ->
  store_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) [] tlb1
    va w bytes data_txns (StoreFault exc fva buffer tlb2) ->
  bus_txns_step route fetch_txns b fetched ->
  bus_txns_step route data_txns fetched before_drains ->
  bus_txns_step route (scalar_drain_txns (hart_sbuf trapped)) before_drains final ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime route
    h b (mkHartMacroObservation (HTrap false (exception_code exc) fva)
      ((fetch_txns ++ data_txns) ++ scalar_drain_txns (hart_sbuf trapped)))
    (set_sbuf trapped []) final.
Proof.
  exact (scalar_source_fp_store_fault_from_served_data_at cfg irqs mtime route
    h b fetched before_drains final fmt rs1 src imm raw 4 tlb1 ic1 tlb2 buffer
    fetch_txns data_txns exc fva).
Qed.
