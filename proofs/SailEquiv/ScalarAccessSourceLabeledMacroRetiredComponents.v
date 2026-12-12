From Stdlib Require Import List ZArith Program.Equality.
From RocqVM.Base Require Import Platform Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart CSR Sv39 FloatOps.
From RocqVMProofs.SailEquiv Require Import SeqMacro SeqMacroOutcome StoreBuffer.

Import ListNotations.

(** Expand a successful labelled macro into its boundary instruction step,
    its event-bus route, and its store-buffer drain route.  This keeps the
    macro's endpoint convention explicit for clients that need to compare
    source instruction endpoints. *)
Theorem scalar_source_labeled_macro_retired_components
    `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    (base size : Z) (h : HartState) (ram : RamState)
    (h' : HartState) (final : RamState) (macro_txns : list BusTxn) :
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime
    (ram_bus_step base size) h ram
    (mkHartMacroObservation HRetired macro_txns) h' final ->
  exists event_txns boundary drain_txns middle,
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h
      (HRetired, HBus event_txns) boundary /\
    bus_txns_step (ram_bus_step base size) event_txns ram middle /\
    bus_txns_step (ram_bus_step base size) drain_txns middle final /\
    h' = set_sbuf boundary [] /\
    drain_txns = map drain_txn (hart_sbuf boundary) /\
    macro_txns = event_txns ++ drain_txns.
Proof.
  intro Hmacro.
  dependent destruction Hmacro.
  match goal with
  | Haction : hart_labeled_boundary_action translate_addr_direct ?cfg0 ?irqs0
      ?mtime0 ?h0 HRetired ?event ?boundary |- _ =>
        dependent destruction Haction
  end.
  all: try solve [unfold waiting_wfi_outcome in *;
    repeat match goal with H : context[if ?b then _ else _] |- _ =>
      destruct b eqn:? in H end; discriminate].
  match goal with
  | Hstep : hart_step_using translate_addr_direct
      (HartOutcome * HartEvent)%type _ ?cfg0 ?irqs0 ?mtime0 ?h0
      (HRetired, HBus ?event_txns) ?boundary,
    Hbus : bus_txns_step (ram_bus_step ?base0 ?size0)
      (hart_event_txns (HBus ?event_txns)) ?ram0 ?middle,
    Hdrain : bus_txns_step (ram_bus_step ?base0 ?size0)
      (map drain_txn (hart_sbuf ?boundary)) ?middle ?final0 |- _ =>
      cbn [hart_event_txns] in Hbus;
      exists event_txns, boundary, (map drain_txn (hart_sbuf boundary)), middle;
      repeat split; try assumption; try reflexivity
  end.
Qed.
