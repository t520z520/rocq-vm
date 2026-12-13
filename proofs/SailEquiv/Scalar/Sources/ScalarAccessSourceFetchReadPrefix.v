(** * Source page-table walks and their read-only RAM prefixes *)
From Stdlib Require Import List.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Sv39.

Import ListNotations.

Definition ram_load_transaction (txn : BusTxn) : Prop :=
  match fst txn with BusLoad _ _ _ => True | _ => False end.

Local Lemma scalar_source_walk_only_loads cfg cs priv access va level table txns result fault :
  sv39_ptw cfg cs priv access va level table txns result fault ->
  Forall ram_load_transaction txns.
Proof. induction 1; repeat constructor; assumption. Qed.

Lemma scalar_source_translation_only_loads cfg cs tlb priv access va txns result :
  translate_addr_direct cfg cs tlb priv access va txns result ->
  Forall ram_load_transaction txns.
Proof.
  inversion 1; subst; try constructor;
    eapply scalar_source_walk_only_loads; eassumption.
Qed.

Lemma scalar_ram_read_prefix base size prefix suffix ram final :
  Forall ram_load_transaction prefix ->
  bus_txns_step (ram_bus_step base size) (prefix ++ suffix) ram final ->
  bus_txns_step (ram_bus_step base size) prefix ram ram /\
  bus_txns_step (ram_bus_step base size) suffix ram final.
Proof.
  intros Hreads. revert ram.
  induction Hreads as [|[req resp] prefix Hload Hreads IH]; intros ram Hrun; cbn in Hrun.
  - split; [constructor|exact Hrun].
  - destruct req as [pa w kind|pa w data|pa w op data];
      cbn [ram_load_transaction fst] in Hload; try contradiction.
    inversion Hrun as [|req' resp' prefix' initial middle finish Hhead Htail]; subst.
    assert (Hsame : middle = ram) by (inversion Hhead; reflexivity).
    subst middle. destruct (IH ram Htail) as [Hprefix Hsuffix].
    split; [econstructor; eassumption|exact Hsuffix].
Qed.
