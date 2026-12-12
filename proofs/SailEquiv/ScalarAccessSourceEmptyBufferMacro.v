(** Lift a served bus boundary action with an empty store buffer into an
    observed macro step, retaining exactly the served transactions. *)
From Stdlib Require Import List.
From RocqVM.Base Require Import Platform Types.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import Hart Sv39 FloatOps.
From RocqVMProofs.SailEquiv Require Import SeqMacro SeqMacroOutcome StoreBuffer.
Import ListNotations.

Theorem scalar_source_empty_buffer_bus_macro
    `{FloatOps} {B : Type} (bus : BusSlaveRel B)
    (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    (h next : HartState) (before after : B)
    (outcome : HartOutcome) (txns : list BusTxn) :
  hart_sbuf h = [] ->
  hart_sbuf next = [] ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (outcome, HBus txns) next ->
  bus_txns_step bus txns before after ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h before
    (mkHartMacroObservation outcome txns) next after.
Proof.
  intros Hempty Hnext Hstep Hbus.
  assert (Hhart : set_sbuf next [] = next).
  { destruct next. cbn in Hnext. now rewrite Hnext. }
  assert (Hobs : mkHartMacroObservation outcome txns =
      mkHartMacroObservation outcome
        (hart_event_txns (HBus txns) ++ map drain_txn (hart_sbuf next))).
  { rewrite Hnext, app_nil_r. reflexivity. }
  assert (Hmacro : hart_labeled_macro_step translate_addr_direct cfg irqs mtime
      bus h before (mkHartMacroObservation outcome txns) (set_sbuf next []) after).
  { rewrite Hobs. eapply LabeledMacro.
    - exact Hempty.
    - apply LabeledBoundaryBus. exact Hstep.
    - exact Hbus.
    - rewrite Hnext. constructor. }
  rewrite Hhart in Hmacro. exact Hmacro.
Qed.
