(** * A PMA-eligible atomic RAM transaction cannot report a bus fault *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import AmoEquivRam ScalarAccessBoardExactPmaAtomicPolicy.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_atomic_request_no_bus_fault
    ram_size hid pa aw acc is_lrsc attrs req before after :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let w := atomic_width_to_access aw in
  0 < ram_size <= 0x80000000 ->
  pma_check_access cfg pa w acc is_lrsc false = Some attrs ->
  ((acc = AccLoad /\ is_lrsc = true /\ req = BusLoad pa w RData)
   \/ (exists data, acc = AccStore /\ is_lrsc = true /\ req = BusStore pa w data)
   \/ (exists op data, acc = AccAMO /\ is_lrsc = false /\ req = BusAMO pa w op data)) ->
  ram_bus_step (vb_ram_base board) (vb_ram_size board) req before BusFault after ->
  False.
Proof.
  intros board cfg w Hsize Hallow Hrequest Hfault.
  set (in_ram := range_contains (vb_ram_base board) (vb_ram_size board) pa w).
  set (selected := if in_ram then Some pma_ram_attrs else None).
  pose proof (scalar_exact_board_atomic_pma_policy ram_size hid pa w Hsize) as Hpolicy.
  change (pma_check_access cfg pa w AccLoad true false = selected /\
    pma_check_access cfg pa w AccStore true false = selected /\
    pma_check_access cfg pa w AccAMO false false = selected) in Hpolicy.
  destruct Hpolicy as (Hload & Hstore & Hamo).
  destruct Hrequest as [(-> & -> & ->) | [(data & -> & -> & ->) |
    (op & data & -> & -> & ->)]].
  all: first [rewrite Hload in Hallow | rewrite Hstore in Hallow | rewrite Hamo in Hallow].
  all: assert (Hrange : in_ram = true) by
    (unfold selected in Hallow; destruct in_ram; congruence).
  all: unfold in_ram in Hrange.
  - inversion Hfault; subst; simpl in *; congruence.
  - inversion Hfault; subst; simpl in *; congruence.
  - destruct (proj1 (ram_amo_fault_exact (vb_ram_base board) (vb_ram_size board)
      pa w op data before after) Hfault) as [[Houtside | Hwidth] _].
    + congruence.
    + destruct aw; cbn [w atomic_width_to_access] in Hwidth; tauto.
Qed.

Local Lemma scalar_bus_txns_fault_at_end {S : Type} (bus : BusSlaveRel S)
    prefix req initial final :
  bus_txns_step bus (prefix ++ [(req, BusFault)]) initial final ->
  exists before, bus req before BusFault final.
Proof.
  revert initial final.
  induction prefix as [|[r response] prefix IH]; intros initial final Hrun;
    cbn [app] in Hrun.
  - inversion Hrun as [|r1 response1 tail start mid finish Hstep Htail]; subst.
    inversion Htail; subst. eexists; eassumption.
  - inversion Hrun as [|r1 response1 tail start mid finish Hstep Htail]; subst.
    exact (IH _ _ Htail).
Qed.

(** The exact-board RAM bus rules out the transaction list appearing in
    [StepUsing_AtomicBusFault], including the matching-reservation SC case. *)
Corollary scalar_exact_board_atomic_bus_fault_impossible
    ram_size hid h ins aw rs1 pa acc is_lrsc attrs req fetch_txns walk_txns ram ram' :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let w := atomic_width_to_access aw in
  0 < ram_size <= 0x80000000 ->
  pma_check_access cfg pa w acc is_lrsc false = Some attrs ->
  ((exists aq rl rd, ins = I_LR aw aq rl rd rs1 /\
      acc = AccLoad /\ is_lrsc = true /\ req = BusLoad pa w RData)
   \/ (exists aq rl rd rs2, ins = I_SC aw aq rl rd rs1 rs2 /\
      acc = AccStore /\ is_lrsc = true /\
      reservation_matches cfg (hart_reservation h) pa = true /\
      req = BusStore pa w (read_xreg h rs2))
   \/ (exists op aq rl rd rs2, ins = I_AMO aw op aq rl rd rs1 rs2 /\
      acc = AccAMO /\ is_lrsc = false /\
      req = BusAMO pa w op (read_xreg h rs2))) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    (fetch_txns ++ walk_txns ++ [(req, BusFault)]) ram ram' ->
  False.
Proof.
  intros board cfg w Hsize Hallow Hkind Hrun.
  rewrite app_assoc in Hrun.
  destruct (scalar_bus_txns_fault_at_end _ _ _ _ _ Hrun) as (before & Hlast).
  eapply (scalar_exact_board_atomic_request_no_bus_fault ram_size hid pa aw acc is_lrsc
    attrs req before ram' Hsize Hallow); [|exact Hlast].
  destruct Hkind as [(aq & rl & rd & _ & Hacc & Hlrsc & Hreq) |
    [(aq & rl & rd & rs2 & _ & Hacc & Hlrsc & _ & Hreq) |
     (op & aq & rl & rd & rs2 & _ & Hacc & Hlrsc & Hreq)]].
  - left. exact (conj Hacc (conj Hlrsc Hreq)).
  - right. left. exists (read_xreg h rs2). exact (conj Hacc (conj Hlrsc Hreq)).
  - right. right. exists op, (read_xreg h rs2). exact (conj Hacc (conj Hlrsc Hreq)).
Qed.
