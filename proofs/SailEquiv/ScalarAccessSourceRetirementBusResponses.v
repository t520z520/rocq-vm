(** Every bus response in a successful handwritten retirement is successful. *)
From Stdlib Require Import List.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import Hart Sv39 FloatOps.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace
  ScalarAccessSourceFetchSuccessTrace ScalarAccessSourceSuccessfulBusResponses.

Import ListNotations.

Local Lemma scalar_load_store_trace_no_fault txns :
  Forall scalar_ram_load_store_success txns ->
  Forall (fun txn => snd txn <> BusFault) txns.
Proof.
  eapply Forall_impl.
  intros txn [_ [value Hresponse]]. rewrite Hresponse. discriminate.
Qed.

Theorem scalar_source_retired_bus_trace_no_fault `{FloatOps}
    cfg irqs mtime h h' txns :
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HRetired, HBus txns) h' ->
  Forall (fun txn => snd txn <> BusFault) txns.
Proof.
  intro Hstep. inversion Hstep; subst; try discriminate.
  all: repeat
    match goal with
    | H : (_, _) = (_, _) |- _ => inversion H; clear H; subst
    | H : HBus _ = HBus _ |- _ => inversion H; clear H; subst
    end.
  all: try discriminate.
  all: repeat rewrite Forall_app.
  all: repeat apply conj.
  all: first
    [ eapply scalar_load_store_trace_no_fault;
      eapply scalar_source_successful_fetch_trace; eassumption
    | eapply scalar_load_store_trace_no_fault;
      eapply scalar_source_load_scalar_success_trace; eassumption
    | eapply scalar_load_store_trace_no_fault;
      eapply scalar_source_store_scalar_success_trace; eassumption
    | eapply scalar_load_store_trace_no_fault;
      eapply scalar_direct_success_translation_load_store_trace; eassumption
    | constructor; [cbn; discriminate|constructor] ].
Qed.
