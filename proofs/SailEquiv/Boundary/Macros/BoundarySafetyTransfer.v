From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SeqMacro
  RamWriteAdapter MacroSchedule.

Import ListNotations.

(* Boundary safety talks about architectural state, platform state (including
   RAM), wait/retire status, and synchronous Sail observations.  It imposes no
   equality on the width or order of intermediate bus transactions. *)
Section BoundarySafetyTransfer.
  Context `{FloatOps} {HB SB : Type}.
  Context (cfg : PlatformConfig) (bus : BusSlaveRel HB)
    (handle : effect_handler_on (ST.regstate * SB)).
  Context (advance_platform : macro_input -> HB -> HB -> Prop).
  Context (admissible : macro_input -> ST.regstate -> SB -> Prop).
  Context (related : HartState -> HB -> ST.regstate -> SB -> Prop).
  Context (observe : macro_input -> list BusTxn -> HartState -> HB ->
    bool -> ST.regstate -> SB -> list SailEvent -> Prop).
  Context (safe : bool -> ST.regstate -> SB -> list SailEvent -> Prop).

  Definition safe_boundary (x : sail_boundary) : Prop :=
    let '(w, s, b, tr) := x in safe w s b tr.

  (* The finite-schedule safety consequence of the one-step
     Sail-to-Hart simulation and the Hart-model safety premise. *)
  Theorem sail_schedule_preserves_boundary_safety
      (inv : HartState -> HB -> ST.regstate -> SB -> Prop)
      (inv_step : forall h hb s b i w s' b' tr ts h' after_cpu hb',
        inv h hb s b ->
        hart_seq_macro_step cfg (input_hart_irqs i) (input_mtime i) bus h hb ts h' after_cpu ->
        advance_platform i after_cpu hb' ->
        related h' hb' s' b' -> observe i ts h' hb' w s' b' tr -> safe w s' b' tr)
      (match_macro : forall h hb s b i w si bi tr,
        related h hb s b -> inv h hb s b -> admissible i s b ->
        sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
          s b w si bi tr ->
        exists ts h' after_cpu hb',
          hart_seq_macro_step cfg (input_hart_irqs i) (input_mtime i) bus h hb ts h' after_cpu /\
          advance_platform i after_cpu hb' /\
          related h' hb' si bi /\ inv h' hb' si bi /\ observe i ts h' hb' w si bi tr)
      s b inputs boundaries sf bf :
    sail_macro_schedule handle admissible s b inputs boundaries sf bf ->
    forall h hb, related h hb s b -> inv h hb s b ->
      exists hf hbf,
        hart_realizes_schedule cfg bus advance_platform related observe h hb inputs boundaries hf hbf /\
        Forall safe_boundary boundaries /\ related hf hbf sf bf.
  Proof.
    intros Hschedule.
    induction Hschedule as [s b | s b i w si bi tr inputs boundaries sf bf Hadmissible Hstep Hrest IH];
      intros h hb Hrel Hinv.
    - exists h, hb. repeat split; [constructor | constructor | exact Hrel].
    - destruct (match_macro h hb s b i w si bi tr Hrel Hinv Hadmissible Hstep)
        as (ts & hi & after_cpu & hb' & Hhart & Hplatform & Hrel' & Hinv' & Hobs).
      destruct (IH hi hb' Hrel' Hinv') as (hf & hbf & Hhart_rest & Hsafe_rest & Hrel_final).
      destruct (hart_seq_macro_step_sound cfg (input_hart_irqs i) (input_mtime i) bus
        h hb ts hi after_cpu Hhart) as [Hpaired Hempty].
      exists hf, hbf. split.
      + eapply HartScheduleNext with (ts := ts) (hi := hi) (after_cpu := after_cpu) (hb := hb'); eassumption.
      + split.
        * constructor.
          -- exact (inv_step h hb s b i w si bi tr ts hi after_cpu hb' Hinv Hhart Hplatform Hrel' Hobs).
          -- exact Hsafe_rest.
        * exact Hrel_final.
  Qed.
End BoundarySafetyTransfer.
