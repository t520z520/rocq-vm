(** * Realize source floating-point store retirement from a served successful write *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome StoreBuffer RamChunks ScalarAccessFpLoadExecution.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_source_fp_store_retirement_from_served_data_at `{FloatOps}
    cfg irqs mtime base size h ram fetched_ram before_drains final_ram
    fmt rs1 src imm raw insn_len tlb1 ic1 tlb2 buffer fetch_txns data_txns :
  let w := scalar_fp_access_width fmt in
  let va := bv_add (read_xreg h rs1) imm in
  let bytes := word_to_le_bytes w (read_freg h src) in
  let h_buffered := set_sbuf (set_icache (set_tlb h tlb2) ic1) buffer in
  let retired := retire_to h_buffered (bv_add_Z (hart_pc h) insn_len) in
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_sbuf h = [] ->
  fp_enabled (hart_csr h) = true ->
  fetch_instr_using translate_addr_direct cfg h fetch_txns
    (FetchOk insn_len raw (Some (I_FStore fmt rs1 src imm)) tlb1 ic1) ->
  store_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) [] tlb1
    va w bytes data_txns (StoreOk buffer tlb2) ->
  bus_txns_step (ram_bus_step base size) fetch_txns ram fetched_ram ->
  bus_txns_step (ram_bus_step base size) data_txns fetched_ram before_drains ->
  bus_txns_step (ram_bus_step base size) (scalar_drain_txns buffer) before_drains final_ram ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime (ram_bus_step base size)
    h ram (mkHartMacroObservation HRetired
      ((fetch_txns ++ data_txns) ++ scalar_drain_txns buffer))
    (set_sbuf retired []) final_ram.
Proof.
  intros w va bytes h_buffered retired Hwait Hpending Hempty Hfp Hfetch Hstore
    Hfetch_bus Hdata_bus Hdrain.
  assert (Hsource_store : store_scalar_using translate_addr_direct cfg
      (hart_csr h) (hart_priv h) (hart_sbuf h) tlb1 va w bytes data_txns
      (StoreOk buffer tlb2)) by now rewrite Hempty.
  assert (Hevent_bus : bus_txns_step (ram_bus_step base size)
      (fetch_txns ++ data_txns) ram before_drains).
  { eapply bus_txns_step_append; eassumption. }
  eapply LabeledMacro with
    (event := HBus (fetch_txns ++ data_txns))
    (h1 := retired) (b1 := before_drains).
  - exact Hempty.
  - apply LabeledBoundaryBus. eapply StepUsing_FP_Store; eassumption.
  - exact Hevent_bus.
  - exact Hdrain.
Qed.

Theorem scalar_source_fp_store_retirement_from_served_data `{FloatOps}
    cfg irqs mtime base size h ram fetched_ram before_drains final_ram
    fmt rs1 src imm raw tlb1 ic1 tlb2 buffer fetch_txns data_txns :
  let w := scalar_fp_access_width fmt in
  let va := bv_add (read_xreg h rs1) imm in
  let bytes := word_to_le_bytes w (read_freg h src) in
  let h_buffered := set_sbuf (set_icache (set_tlb h tlb2) ic1) buffer in
  let retired := retire_to h_buffered (bv_add_Z (hart_pc h) 4) in
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_sbuf h = [] ->
  fp_enabled (hart_csr h) = true ->
  fetch_instr_using translate_addr_direct cfg h fetch_txns
    (FetchOk 4 raw (Some (I_FStore fmt rs1 src imm)) tlb1 ic1) ->
  store_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) [] tlb1
    va w bytes data_txns (StoreOk buffer tlb2) ->
  bus_txns_step (ram_bus_step base size) fetch_txns ram fetched_ram ->
  bus_txns_step (ram_bus_step base size) data_txns fetched_ram before_drains ->
  bus_txns_step (ram_bus_step base size) (scalar_drain_txns buffer) before_drains final_ram ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime (ram_bus_step base size)
    h ram (mkHartMacroObservation HRetired
      ((fetch_txns ++ data_txns) ++ scalar_drain_txns buffer))
    (set_sbuf retired []) final_ram.
Proof.
  exact (scalar_source_fp_store_retirement_from_served_data_at
    cfg irqs mtime base size h ram fetched_ram before_drains final_ram
    fmt rs1 src imm raw 4 tlb1 ic1 tlb2 buffer fetch_txns data_txns).
Qed.
