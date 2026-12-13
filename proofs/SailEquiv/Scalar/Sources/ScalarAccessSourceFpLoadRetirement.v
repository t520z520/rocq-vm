(** * Source floating-point load retirement from served fetch and read transactions *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome ScalarAccessFpLoadExecution RamChunks IrqEquivActive.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_source_fp_load_retirement_from_served_data_at `{FloatOps} {B}
    (bus : BusSlaveRel B) cfg irqs mtime h initial after_fetch final
    fmt rs rd imm raw ilen tlb_fetch ic tlb_load value fetch_txns data_txns :
  let w := scalar_fp_access_width fmt in
  let va := bv_add (read_xreg h rs) imm in
  let hf := set_icache (set_tlb h tlb_load) ic in
  let raw_value := le_bytes_to_word64 value in
  let dest := match fmt with Fp32 => box_f32 (bv_extract 0 32 raw_value) | Fp64 => raw_value end in
  let retired := retire_to (write_freg hf rd dest) (bv_add_Z (hart_pc h) ilen) in
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_sbuf h = [] ->
  fp_enabled (hart_csr h) = true ->
  fetch_instr_using translate_addr_direct cfg h fetch_txns
    (FetchOk ilen raw (Some (I_FLoad fmt rd rs imm)) tlb_fetch ic) ->
  load_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) [] tlb_fetch
    va w data_txns (LoadOk value tlb_load) ->
  bus_txns_step bus fetch_txns initial after_fetch ->
  bus_txns_step bus data_txns after_fetch final ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h initial
    (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired final.
Proof.
  intros w va hf raw_value dest retired Hwait Hnone Hempty Hfp Hfetch Hload Hfetch_bus Hdata_bus.
  assert (Hsource_load : load_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h)
    (hart_sbuf h) tlb_fetch va w data_txns (LoadOk value tlb_load))
    by now rewrite Hempty.
  assert (Hstep : hart_step_direct_labeled cfg irqs mtime h
    (HRetired, HBus (fetch_txns ++ data_txns)) retired).
  { eapply StepUsing_FP_Load; eassumption. }
  assert (Hbus : bus_txns_step bus (fetch_txns ++ data_txns) initial final).
  { eapply bus_txns_step_append; eassumption. }
  assert (Hretired : hart_sbuf retired = []) by exact Hempty.
  pose proof (LabeledMacro translate_addr_direct cfg irqs mtime bus h initial
    HRetired (HBus (fetch_txns ++ data_txns)) retired final final
    Hempty (LabeledBoundaryBus _ _ _ _ _ _ _ _ Hstep) Hbus) as Hmacro.
  rewrite Hretired in Hmacro. cbn in Hmacro.
  specialize (Hmacro (BusTxns_Nil bus final)).
  rewrite app_nil_r, (set_sbuf_nil_of_empty retired Hretired) in Hmacro.
  exact Hmacro.
Qed.

Theorem scalar_source_fp_load_retirement_from_served_data `{FloatOps} {B}
    (bus : BusSlaveRel B) cfg irqs mtime h initial after_fetch final
    fmt rs rd imm raw tlb_fetch ic tlb_load value fetch_txns data_txns :
  let w := scalar_fp_access_width fmt in
  let va := bv_add (read_xreg h rs) imm in
  let hf := set_icache (set_tlb h tlb_load) ic in
  let raw_value := le_bytes_to_word64 value in
  let dest := match fmt with Fp32 => box_f32 (bv_extract 0 32 raw_value) | Fp64 => raw_value end in
  let retired := retire_to (write_freg hf rd dest) (bv_add_Z (hart_pc h) 4) in
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_sbuf h = [] ->
  fp_enabled (hart_csr h) = true ->
  fetch_instr_using translate_addr_direct cfg h fetch_txns
    (FetchOk 4 raw (Some (I_FLoad fmt rd rs imm)) tlb_fetch ic) ->
  load_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) [] tlb_fetch
    va w data_txns (LoadOk value tlb_load) ->
  bus_txns_step bus fetch_txns initial after_fetch ->
  bus_txns_step bus data_txns after_fetch final ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h initial
    (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired final.
Proof.
  exact (scalar_source_fp_load_retirement_from_served_data_at
    bus cfg irqs mtime h initial after_fetch final
    fmt rs rd imm raw 4 tlb_fetch ic tlb_load value fetch_txns data_txns).
Qed.
