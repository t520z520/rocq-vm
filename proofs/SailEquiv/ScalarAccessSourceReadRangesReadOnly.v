(** * RAM read-only behavior for every direct source read-range outcome *)
From Stdlib Require Import List ZArith.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceFetchReadPrefix.

Import ListNotations.

Lemma scalar_read_chunks_trace_loads sbuf checks reads result :
  scalar_read_chunks sbuf checks reads result -> Forall ram_load_transaction reads.
Proof.
  induction 1.
  - constructor.
  - constructor.
  - repeat constructor.
  - constructor; [exact I|assumption].
Qed.

Lemma scalar_read_ranges_direct_trace_loads cfg cs priv sbuf tlb ranges reads result :
  scalar_read_ranges translate_addr_direct cfg cs priv sbuf tlb ranges reads result ->
  Forall ram_load_transaction reads.
Proof.
  intro Hread. induction Hread as
    [tlb0
    |tlb0 va len rest reads exc Hwalk
    |tlb0 va len rest reads pa tlb' Hwalk Hpma
    |tlb0 va len rest walk pa tlb' attrs chunks fault Hwalk Hpma Hmode Hchunks
    |tlb0 va len rest walk pa tlb' attrs chunks bytes tail result Hwalk Hpma Hmode Hchunks Htail IH].
  - constructor.
  - eapply scalar_source_translation_only_loads; eassumption.
  - eapply scalar_source_translation_only_loads; eassumption.
  - apply Forall_app. split.
    + eapply scalar_source_translation_only_loads; eassumption.
    + eapply scalar_read_chunks_trace_loads; eassumption.
  - apply Forall_app. split.
    + eapply scalar_source_translation_only_loads; eassumption.
    + apply Forall_app. split.
      * eapply scalar_read_chunks_trace_loads; eassumption.
      * exact IH.
Qed.

Lemma scalar_direct_read_ranges_ram_preserves base size ram cfg cs priv sbuf tlb ranges reads result final :
  scalar_read_ranges translate_addr_direct cfg cs priv sbuf tlb ranges reads result ->
  bus_txns_step (ram_bus_step base size) reads ram final -> final = ram.
Proof.
  intros Hread Hbus.
  pose proof (scalar_read_ranges_direct_trace_loads cfg cs priv sbuf tlb ranges reads result Hread)
    as Hloads.
  destruct (scalar_ram_read_prefix base size reads [] ram final Hloads
    ltac:(rewrite app_nil_r; exact Hbus)) as (_ & Hempty).
  inversion Hempty. reflexivity.
Qed.
