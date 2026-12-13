(** * Lifting direct hart macro observations into the relaxed model *)
From Stdlib Require Import List.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39.
From RocqVMProofs.SailEquiv Require Import SeqMacro SeqMacroOutcome DirectRelaxedHartStep.

Local Lemma direct_labeled_boundary_in_relaxed_cache `{FloatOps}
    cfg irqs mtime h outcome event h' :
  hart_labeled_boundary_action translate_addr_direct cfg irqs mtime h outcome event h' ->
  exists cache,
    hart_labeled_boundary_action translate_addr cfg irqs mtime h outcome event (set_tlb h' cache) /\
    hart_tlb h' ⊆ cache.
Proof.
  intros Hstep. destruct Hstep as [h outcome trace h' Hrun|h irq Hwait Hselect|h Hwait].
  - destruct (direct_hart_step_in_relaxed_cache _ _ _ _ _ _ _ _ Hrun)
      as (cache & Hrelaxed & Hincl).
    exists cache. split; [now apply LabeledBoundaryBus|exact Hincl].
  - exists (hart_tlb (apply_trap h true (interrupt_code irq)
        (Z_to_bv 64 0))).
    split; [|reflexivity].
    replace (set_tlb _ _) with (apply_trap h true (interrupt_code irq) (Z_to_bv 64 0))
      by (generalize (apply_trap h true (interrupt_code irq) (Z_to_bv 64 0)); intros []; reflexivity).
    now apply LabeledBoundaryInterrupt.
  - exists (hart_tlb (step_waiting_wfi irqs mtime h)).
    split; [|reflexivity].
    replace (set_tlb _ _) with (step_waiting_wfi irqs mtime h)
      by (generalize (step_waiting_wfi irqs mtime h); intros []; reflexivity).
    now apply LabeledBoundaryWait.
Qed.

Theorem direct_hart_macro_in_relaxed_cache `{FloatOps} {B}
    cfg irqs mtime (bus : BusSlaveRel B) h before observation h' after :
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h before observation h' after ->
  exists cache,
    hart_labeled_macro_step translate_addr cfg irqs mtime bus h before observation
      (set_tlb h' cache) after /\ hart_tlb h' ⊆ cache.
Proof.
  intros Hmacro.
  destruct Hmacro as [h before outcome event body middle after Hempty Hbody Hbus Hdrain].
  destruct (direct_labeled_boundary_in_relaxed_cache cfg irqs mtime h outcome event body Hbody)
    as (cache & Hrelaxed & Hincl).
  exists cache. split; [|exact Hincl].
  change (set_tlb (set_sbuf body nil) cache) with (set_sbuf (set_tlb body cache) nil).
  eapply LabeledMacro with (h1 := set_tlb body cache); eassumption.
Qed.

Local Lemma relaxed_steps_drop_extra_entries `{FloatOps} {B}
    cfg irqs mtime (bus : BusSlaveRel B) h before trace h_after after cache :
  paired_steps cfg irqs mtime bus h before trace h_after after ->
  cache ⊆ hart_tlb h_after ->
  paired_steps cfg irqs mtime bus h before trace (set_tlb h_after cache) after.
Proof.
  intros Hsteps Hincl.
  induction Hsteps as [h b|h b ev h1 b1 ts h2 b2 Hstep Hbus Htail IH].
  - change ([] : list BusTxn) with (hart_event_txns HInternal ++ nil).
    eapply PairedNext with (ev := HInternal) (h1 := set_tlb h cache) (b1 := b).
    + now apply Step_TlbEvict.
    + constructor.
    + constructor.
  - eapply PairedNext; [exact Hstep|exact Hbus|now apply IH].
Qed.

(** The relaxed execution has the exact direct endpoint after one internal
    TLB eviction. The eviction contributes no bus event, so the complete
    transaction trace and final bus state agree. *)
Theorem direct_hart_macro_reproduced_by_relaxed_steps `{FloatOps} {B}
    cfg irqs mtime (bus : BusSlaveRel B) h before observation h' after :
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h before observation h' after ->
  paired_steps cfg irqs mtime bus h before (macro_bus_trace observation) h' after.
Proof.
  intros Hmacro. destruct observation as [outcome footprint].
  destruct (direct_hart_macro_in_relaxed_cache cfg irqs mtime bus h before
    (mkHartMacroObservation outcome footprint) h' after Hmacro) as (cache & Hrelaxed & Hincl).
  pose proof (hart_macro_outcome_erase translate_addr cfg irqs mtime bus h before outcome
    footprint (set_tlb h' cache) after Hrelaxed) as Hseq.
  destruct (hart_seq_macro_step_sound cfg irqs mtime bus h before footprint
    (set_tlb h' cache) after Hseq) as [Hsteps _].
  assert (Hexact : set_tlb (set_tlb h' cache) (hart_tlb h') = h') by (destruct h'; reflexivity).
  rewrite <- Hexact.
  apply relaxed_steps_drop_extra_entries; [exact Hsteps | exact Hincl].
Qed.
