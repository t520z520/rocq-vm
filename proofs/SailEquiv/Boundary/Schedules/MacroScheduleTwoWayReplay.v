(** * Lift local macro agreement to finite executions in either direction *)
From Stdlib Require Import List.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro MacroSchedule
  SeqMacroOutcome ScheduledOutcomeUniqueness BoundaryOutcomeAgreement.

Import ListNotations.

Section ScheduleAgreement.
Context {Source Memory : Type}.
Context (handle : effect_handler_on (ST.regstate * Memory)).
Context (admissible : macro_input -> ST.regstate -> Memory -> Prop).
Context (related : Source -> ST.regstate -> Memory -> Prop).
Context (source_step : macro_input -> Source -> HartOutcome -> Source -> Prop).

Inductive source_outcome_schedule :
    Source -> list macro_input -> list HartOutcome -> Source -> Prop :=
| SourceOutcomeDone state : source_outcome_schedule state [] [] state
| SourceOutcomeNext state i label middle inputs labels final :
    source_step i state label middle ->
    source_outcome_schedule middle inputs labels final ->
    source_outcome_schedule state (i :: inputs) (label :: labels) final.

Definition source_macro_sail_forward : Prop :=
  forall source s mem i label next,
    related source s mem ->
    source_step i source label next ->
    admissible i s mem /\
    exists waiting sf mf trace,
      sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
        s mem waiting sf mf trace /\
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace label /\
      related next sf mf.

Definition source_macro_sail_backward : Prop :=
  forall source s mem i waiting sf mf trace label,
    related source s mem ->
    admissible i s mem ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting sf mf trace ->
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s mem waiting trace label ->
    exists next, source_step i source label next /\ related next sf mf.

Theorem lift_source_outcome_schedule_to_sail source inputs labels final :
  source_macro_sail_forward ->
  source_outcome_schedule source inputs labels final ->
  forall s mem, related source s mem ->
  exists rounds sf mf,
    sail_macro_schedule handle admissible s mem inputs rounds sf mf /\
    sail_schedule_outcomes handle s mem inputs rounds labels /\
    related final sf mf.
Proof.
  intros Hforward Hsource. induction Hsource as
    [source | source i label middle inputs labels final Hstep Htail IH];
    intros s mem Hrelated.
  - exists [], s, mem. split; [constructor|]. split; [constructor|exact Hrelated].
  - destruct (Hforward source s mem i label middle Hrelated Hstep)
      as (Hadmit & waiting & si & mi & trace & Hrun & Hlabel & Hmiddle).
    destruct (IH si mi Hmiddle) as (rounds & sf & mf & Hschedule & Hlabels & Hfinal).
    exists ((waiting, si, mi, trace) :: rounds), sf, mf.
    split; [econstructor; eassumption|].
    split; [econstructor; eassumption|exact Hfinal].
Qed.

Theorem lift_sail_outcome_schedule_to_source s mem inputs rounds sf mf labels :
  source_macro_sail_backward ->
  sail_macro_schedule handle admissible s mem inputs rounds sf mf ->
  sail_schedule_outcomes handle s mem inputs rounds labels ->
  forall source, related source s mem ->
  exists final, source_outcome_schedule source inputs labels final /\ related final sf mf.
Proof.
  intros Hbackward Hschedule. revert labels.
  induction Hschedule as
    [s mem | s mem i waiting si mi trace inputs rounds sf mf Hadmit Hrun Htail IH];
    intros labels Hlabels source Hrelated.
  - inversion Hlabels; subst. exists source. split; [constructor|exact Hrelated].
  - inversion Hlabels as
      [|s0 m0 i0 w0 si0 mi0 tr0 inputs0 rounds0 label tail Hrun0 Hlabel Hlabels_tail].
    subst.
    destruct (Hbackward source s mem i waiting si mi trace label Hrelated Hadmit Hrun Hlabel)
      as (middle & Hstep & Hmiddle).
    destruct (IH tail Hlabels_tail middle Hmiddle) as (final & Hfinal & Hrelated_final).
    exists final. split; [econstructor; eassumption|exact Hrelated_final].
Qed.
End ScheduleAgreement.
