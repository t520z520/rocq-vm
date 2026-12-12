(** * Labeled source retirement for a fetched FENCE.I instruction *)
From Stdlib Require Import List ZArith.
From stdpp Require Import base bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVMProofs.SailEquiv Require Import SeqMacro SeqMacroOutcome StoreBuffer.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_fencei_labeled_source_retirement_from_fetch `{FloatOps}
    {B : Type} cfg irqs mtime (bus : BusSlaveRel B) h ram txns raw tlb ic bfinal :
  let retired := retire_to (set_icache (set_tlb h tlb) ∅) (bv_add_Z (hart_pc h) 4) in
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some I_FenceI) tlb ic) ->
  bus_txns_step bus txns ram bfinal ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
    (mkHartMacroObservation HRetired txns) (set_sbuf retired []) bfinal.
Proof.
  intros retired Hempty Hwait Hnone Hfetch Hbus.
  assert (Hretired_empty : hart_sbuf retired = []) by exact Hempty.
  assert (Hdrain : bus_txns_step bus (map drain_txn (hart_sbuf retired)) bfinal bfinal).
  { rewrite Hretired_empty. constructor. }
  assert (Hretire : hart_labeled_boundary_action translate_addr_direct cfg irqs mtime h
    HRetired (HBus txns) retired).
  { apply LabeledBoundaryBus. eapply StepUsing_FenceI; eassumption. }
  pose proof (LabeledMacro translate_addr_direct cfg irqs mtime bus h ram
    HRetired (HBus txns) retired bfinal bfinal Hempty Hretire Hbus Hdrain) as Hmacro.
  cbn [hart_event_txns] in Hmacro.
  rewrite Hretired_empty, app_nil_r in Hmacro. exact Hmacro.
Qed.
