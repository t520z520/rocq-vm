(** * Determinism of writes served by the source RAM bus *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart.

Import ListNotations.

Lemma scalar_ram_bus_step_deterministic base size req before reply1 reply2 after1 after2 :
  ram_bus_step base size req before reply1 after1 ->
  ram_bus_step base size req before reply2 after2 ->
  reply1 = reply2 /\ after1 = after2.
Proof.
  intros Hstep1 Hstep2.
  destruct Hstep1; inversion Hstep2; subst; cbn beta iota zeta in *;
    try (split; reflexivity); try congruence.
  all: repeat match goal with
  | H : _ \/ _ |- _ => destruct H
  | H : _ /\ _ |- _ => destruct H
  end.
  all: try congruence; subst; split; reflexivity.
Qed.

Lemma scalar_ram_bus_txns_deterministic base size txns before after1 after2 :
  bus_txns_step (ram_bus_step base size) txns before after1 ->
  bus_txns_step (ram_bus_step base size) txns before after2 ->
  after1 = after2.
Proof.
  intros Hleft. revert after2.
  induction Hleft as [current|req reply tail current mid final Hhead Htail IH]; intros after2 Hright.
  - inversion Hright. reflexivity.
  - inversion Hright as [|req' reply' tail' current' mid' final' Hhead' Htail']; subst.
    destruct (scalar_ram_bus_step_deterministic base size req current reply reply mid mid' Hhead Hhead')
      as [_ ->].
    now apply IH.
Qed.
