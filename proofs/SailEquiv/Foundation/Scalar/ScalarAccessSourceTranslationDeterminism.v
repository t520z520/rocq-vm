(** * Determinism of source translations with an executed RAM trace *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39.

Import ListNotations.
Open Scope Z_scope.

(** Both replies to a RAM load are determined by its aperture check.
    Neither reply changes the memory used for the remainder of the trace. *)
Lemma scalar_ram_load_trace_head base size pa width kind ram reply rest final :
  bus_txns_step (ram_bus_step base size) ((BusLoad pa width kind, reply) :: rest) ram final ->
  reply = (if range_contains base size pa width
    then BusOk (le_bytes_to_word64 (mem_read_bytes ram pa (width_bytes width)))
    else BusFault) /\
  bus_txns_step (ram_bus_step base size) rest ram final.
Proof.
  intro Hbus.
  inversion Hbus as [|req resp tail initial middle after Hread Htail]; subst.
  inversion Hread; subst; cbn beta iota zeta in *.
  all: split; [|exact Htail].
  all: match goal with
    | Hrange : range_contains _ _ _ _ = _ |- _ => now rewrite Hrange
    end.
Qed.

Local Ltac compare_ptw_ram_heads Hbus1 Hbus2 :=
  lazymatch type of Hbus1 with
  | bus_txns_step (ram_bus_step ?base ?size)
      ((BusLoad ?pa1 W8 RPTW, ?reply1) :: ?tail1) ?ram ?final1 =>
    lazymatch type of Hbus2 with
    | bus_txns_step (ram_bus_step _ _)
        ((BusLoad ?pa2 W8 RPTW, ?reply2) :: ?tail2) _ ?final2 =>
      let Hvalue1 := fresh "Hread_value" in
      let Hvalue2 := fresh "Hread_value" in
      let Htail1 := fresh "Hbus_tail" in
      let Htail2 := fresh "Hbus_tail" in
      let Hreply := fresh "Hreply" in
      destruct (scalar_ram_load_trace_head base size pa1 W8 RPTW
        ram reply1 tail1 final1 Hbus1) as [Hvalue1 Htail1];
      destruct (scalar_ram_load_trace_head base size pa2 W8 RPTW
        ram reply2 tail2 final2 Hbus2) as [Hvalue2 Htail2];
      assert (Hreply : reply1 = reply2) by (exact (eq_trans Hvalue1 (eq_sym Hvalue2)));
      clear Hvalue1 Hvalue2;
      first [discriminate Hreply | injection Hreply as ?; subst]
    end
  end.

Theorem scalar_source_ptw_ram_deterministic base size ram cfg cs eff acc va
    level table txns1 leaf1 err1 :
  sv39_ptw cfg cs eff acc va level table txns1 leaf1 err1 ->
  forall txns2 leaf2 err2,
    sv39_ptw cfg cs eff acc va level table txns2 leaf2 err2 ->
    bus_txns_step (ram_bus_step base size) txns1 ram ram ->
    bus_txns_step (ram_bus_step base size) txns2 ram ram ->
    txns1 = txns2 /\ leaf1 = leaf2 /\ err1 = err2.
Proof.
  intro Hleft.
  induction Hleft; intros txns2 leaf2 err2 Hright Hbus1 Hbus2;
    inversion Hright; subst; cbn beta iota zeta in *.
  all: repeat match goal with d := _ |- _ => unfold d in *; clear d end.
  all: try solve [repeat split; reflexivity].
  all: try solve [exfalso; intuition congruence].
  all: compare_ptw_ram_heads Hbus1 Hbus2.
  all: try solve [repeat split; reflexivity].
  all: try solve [exfalso; intuition congruence].
  all: match goal with
  | Hnext : sv39_ptw _ _ _ _ _ _ _ ?rest2 ?res2 ?fault2,
    Htail1 : bus_txns_step (ram_bus_step ?start ?extent) _ ?memory ?memory,
    Htail2 : bus_txns_step (ram_bus_step ?start ?extent) ?rest2 ?memory ?memory |- _ =>
      let Htrace := fresh "Htrace" in
      let Hleaf := fresh "Hleaf" in
      let Herror := fresh "Herror" in
      destruct (IHHleft rest2 res2 fault2 Hnext Htail1 Htail2) as (Htrace & Hleaf & Herror);
      rewrite Htrace, Hleaf, Herror; now repeat split
  end.
Qed.

(** Direct translation has a unique result and walk trace whenever both
    candidate traces can actually run on the same initial RAM. In the
    walk-success case the exact trace also determines the cached G bit. *)
Theorem scalar_source_direct_translation_ram_deterministic base size ram cfg cs tlb priv acc va
    txns1 result1 txns2 result2 :
  translate_addr_direct cfg cs tlb priv acc va txns1 result1 ->
  translate_addr_direct cfg cs tlb priv acc va txns2 result2 ->
  bus_txns_step (ram_bus_step base size) txns1 ram ram ->
  bus_txns_step (ram_bus_step base size) txns2 ram ram ->
  txns1 = txns2 /\ result1 = result2.
Proof.
  intros Hleft Hright Hbus1 Hbus2.
  inversion Hleft; inversion Hright; subst; cbn beta iota zeta in *.
  all: repeat match goal with d := _ |- _ => unfold d in *; clear d end.
  all: try solve [split; congruence].
  all: try solve [exfalso; intuition congruence].
  all: match goal with
  | Hwalk1 : sv39_ptw _ _ _ _ _ _ _ ?left ?leaf1 ?fault1,
    Hwalk2 : sv39_ptw _ _ _ _ _ _ _ ?right ?leaf2 ?fault2 |- ?left = ?right /\ _ =>
      let Hsame := fresh "Hsame" in
      assert (Hsame : left = right /\ leaf1 = leaf2 /\ fault1 = fault2)
        by (eapply scalar_source_ptw_ram_deterministic;
          [exact Hwalk1|exact Hwalk2|exact Hbus1|exact Hbus2]);
      let Htrace := fresh "Htrace" in
      let Hleaf := fresh "Hleaf" in
      let Herror := fresh "Herror" in
      destruct Hsame as (Htrace & Hleaf & Herror);
      split; [exact Htrace|];
      inversion Hleaf; inversion Herror; subst; reflexivity
  end.
Qed.
