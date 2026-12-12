From Stdlib Require Import List Program.Equality.
From RocqVM.Base Require Import Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart Sv39 FloatOps.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceFetchReadPrefix.

Import ListNotations.

Local Lemma scalar_retired_step_half_fetch_only_loads cfg cs tlb ic priv va txns res :
  fetch_half_using translate_addr_direct cfg cs tlb ic priv va txns res ->
  Forall ScalarAccessSourceFetchReadPrefix.ram_load_transaction txns.
Proof.
  destruct 1;
    try solve [eapply ScalarAccessSourceFetchReadPrefix.scalar_source_translation_only_loads;
      eassumption];
    apply Forall_app; split.
  all: first [eapply ScalarAccessSourceFetchReadPrefix.scalar_source_translation_only_loads; eassumption
    |apply Forall_cons; [exact I|apply Forall_nil]
    |apply Forall_nil].
Qed.

Local Lemma scalar_retired_step_fetch_only_loads cfg h txns res :
  fetch_instr_direct cfg h txns res ->
  Forall ScalarAccessSourceFetchReadPrefix.ram_load_transaction txns.
Proof.
  intros Hfetch. assert (Hloads : Forall
      ScalarAccessSourceFetchReadPrefix.ram_load_transaction txns).
  { destruct Hfetch; try solve [constructor];
      try solve [eapply scalar_retired_step_half_fetch_only_loads; eassumption];
      apply Forall_app; split;
      eapply scalar_retired_step_half_fetch_only_loads; eassumption. }
  exact Hloads.
Qed.

(** A HRetired source step always has a served instruction fetch as the
    leading part of its bus event.  Memory instructions may append their data
    transactions; all other fetched instructions have an empty suffix. *)
Theorem scalar_source_retired_step_fetch_prefix
    `{FloatOps} cfg irqs mtime h event_txns h' :
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HRetired, HBus event_txns) h' ->
  exists fetch_txns observed suffix,
    fetch_instr_direct cfg h fetch_txns observed /\
    event_txns = fetch_txns ++ suffix /\
    Forall ScalarAccessSourceFetchReadPrefix.ram_load_transaction fetch_txns.
Proof.
  intros Hstep.
  dependent destruction Hstep.
  all: match goal with
  | Hfetch : fetch_instr_using translate_addr_direct ?cfg0 ?h0 ?fetch_txns ?observed |- _ =>
      first [exists fetch_txns, observed, []; split; [exact Hfetch|];
             split; [rewrite app_nil_r; reflexivity|]
            |exists fetch_txns, observed; eexists; split; [exact Hfetch|];
             split; [reflexivity|]];
      eapply scalar_retired_step_fetch_only_loads; exact Hfetch
  end.
Qed.
