(** * Derive a forward rule from backward exact matching on deterministic source rounds *)
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  MacroSchedule SeqMacroOutcome BoundaryOutcomeAgreement MacroScheduleTwoWayReplay.

Section ForwardFromDeterminacy.
Context {Source Memory : Type}.
Context (handle : effect_handler_on (ST.regstate * Memory)).
Context (admissible : macro_input -> ST.regstate -> Memory -> Prop).
Context (related : Source -> ST.regstate -> Memory -> Prop).
Context (source_step : macro_input -> Source -> HartOutcome -> Source -> Prop).

Theorem source_macro_forward_from_backward_and_endpoint_agreement
    (same_endpoint : Source -> Source -> Prop) :
  source_macro_sail_backward handle admissible related source_step ->
  (forall compared witness s mem,
    same_endpoint compared witness ->
    related witness s mem ->
    related compared s mem) ->
  (forall i source label_a next_a label_b next_b,
    source_step i source label_a next_a ->
    source_step i source label_b next_b ->
    label_a = label_b /\ same_endpoint next_a next_b) ->
  (forall i source label next s mem,
    related source s mem ->
    source_step i source label next ->
    admissible i s mem /\
    exists waiting sf mf trace observed,
      sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
        s mem waiting sf mf trace /\
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace observed) ->
  source_macro_sail_forward handle admissible related source_step.
Proof.
  intros Hbackward Hrelated Hunique Hexists source s mem i label next Hstart Hstep.
  destruct (Hexists i source label next s mem Hstart Hstep)
    as (Hadmit & waiting & sf & mf & trace & observed & Hrun & Hlabel).
  destruct (Hbackward source s mem i waiting sf mf trace observed
    Hstart Hadmit Hrun Hlabel) as (replay & Hstep' & Hfinal).
  destruct (Hunique i source label next observed replay Hstep Hstep') as [<- Hendpoint].
  split; [exact Hadmit|].
  exists waiting, sf, mf, trace.
  exact (conj Hrun (conj Hlabel (Hrelated next replay sf mf Hendpoint Hfinal))).
Qed.

Theorem source_macro_forward_from_backward_and_determinacy :
  source_macro_sail_backward handle admissible related source_step ->
  (forall i source label_a next_a label_b next_b,
    source_step i source label_a next_a ->
    source_step i source label_b next_b ->
    label_a = label_b /\ next_a = next_b) ->
  (forall i source label next s mem,
    related source s mem ->
    source_step i source label next ->
    admissible i s mem /\
    exists waiting sf mf trace observed,
      sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
        s mem waiting sf mf trace /\
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace observed) ->
  source_macro_sail_forward handle admissible related source_step.
Proof.
  intros Hbackward Hunique Hexists.
  apply (source_macro_forward_from_backward_and_endpoint_agreement eq).
  - exact Hbackward.
  - intros compared witness s mem ->. trivial.
  - exact Hunique.
  - exact Hexists.
Qed.
End ForwardFromDeterminacy.
