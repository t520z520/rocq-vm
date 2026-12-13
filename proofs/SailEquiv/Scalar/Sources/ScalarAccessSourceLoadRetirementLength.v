(** * Realize a served LOAD retirement at the actual fetch length *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome StoreBuffer RamChunks.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_source_load_retirement_from_served_data_at_length `{FloatOps}
    cfg irqs mtime base size h ram w (signed : bool) rd rs imm
    len raw tlb1 ic1 tlb2 bytes fetch_txns data_txns :
  let va := bv_add (read_xreg h rs) imm in
  let value := if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes in
  let h_read := set_icache (set_tlb h tlb2) ic1 in
  let retired := retire_to (write_xreg h_read rd value) (bv_add_Z (hart_pc h) len) in
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_sbuf h = [] ->
  fetch_instr_using translate_addr_direct cfg h fetch_txns
    (FetchOk len raw (Some (I_Load w signed rd rs imm)) tlb1 ic1) ->
  load_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) [] tlb1
    va w data_txns (LoadOk bytes tlb2) ->
  bus_txns_step (ram_bus_step base size) fetch_txns ram ram ->
  bus_txns_step (ram_bus_step base size) data_txns ram ram ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime (ram_bus_step base size)
    h ram (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired ram.
Proof.
  intros va value h_read retired Hwait Hpending Hempty Hfetch Hload Hfetch_bus Hdata_bus.
  assert (Hsource : load_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h)
    (hart_sbuf h) tlb1 va w data_txns (LoadOk bytes tlb2)) by now rewrite Hempty.
  assert (Hbus : bus_txns_step (ram_bus_step base size) (fetch_txns ++ data_txns) ram ram)
    by (eapply bus_txns_step_append; eassumption).
  assert (Hretired_empty : hart_sbuf retired = []).
  { unfold retired, h_read, retire_to, set_csr, set_pc, write_xreg.
    destruct (decidable.bool_decide (bv_unsigned rd = 0)); exact Hempty. }
  replace (fetch_txns ++ data_txns) with
    ((fetch_txns ++ data_txns) ++ map drain_txn (hart_sbuf retired))
    by (rewrite Hretired_empty, app_nil_r; reflexivity).
  replace retired with (set_sbuf retired []) at 2.
  - eapply LabeledMacro with (event := HBus (fetch_txns ++ data_txns)) (h1 := retired) (b1 := ram).
    + exact Hempty.
    + apply LabeledBoundaryBus. eapply StepUsing_Load; eassumption.
    + exact Hbus.
    + rewrite Hretired_empty. constructor.
  - destruct retired; cbn in Hretired_empty. now subst.
Qed.
