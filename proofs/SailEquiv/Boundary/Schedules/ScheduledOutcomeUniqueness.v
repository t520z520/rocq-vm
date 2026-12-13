(** * Deterministic architectural outcome labels for scheduled Sail macros *)
From Stdlib Require Import List.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro MacroSchedule
  RamWriteAdapter BoundaryOutcomeAgreement.

Import ListNotations.

(* A finite schedule records post-step state and trace, but not the
   architectural meaning of the generated Step. This relation adds a
   recognized HartOutcome label to each scheduled boundary. It is partial:
   generated Step constructors outside [sail_architectural_outcome]'s
   observation domain need no label. *)
Inductive sail_schedule_outcomes {B}
    (handle : effect_handler_on (ST.regstate * B)) :
    ST.regstate -> B -> list macro_input ->
    list (bool * ST.regstate * B * list SailEvent) -> list HartOutcome -> Prop :=
| SailOutcomesDone s b :
    sail_schedule_outcomes handle s b [] [] []
| SailOutcomesNext s b i waiting s' b' trace inputs boundaries outcome outcomes :
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s b waiting s' b' trace ->
    sail_macro_observes_hart_outcome handle (input_step_no i)
      (input_exit_wait i) s b waiting trace outcome ->
    sail_schedule_outcomes handle s' b' inputs boundaries outcomes ->
    sail_schedule_outcomes handle s b (i :: inputs)
      ((waiting, s', b', trace) :: boundaries) (outcome :: outcomes).

(* Once the actual macro boundaries are fixed, any architectural outcome
   labels carried by them are fixed as well. This lifts the single-step
   result across a finite, externally scheduled run. *)
Theorem sail_schedule_outcomes_unique {B}
    (handle : effect_handler_on (ST.regstate * B))
    s b inputs boundaries outcomes_a outcomes_b :
  sail_schedule_outcomes handle s b inputs boundaries outcomes_a ->
  sail_schedule_outcomes handle s b inputs boundaries outcomes_b ->
  outcomes_a = outcomes_b.
Proof.
  intros Ha. revert outcomes_b.
  induction Ha as
    [s b
    | s b i waiting s' b' trace inputs boundaries outcome outcomes
        Hstep Hout Htail IH];
    intros outcomes_b Hb.
  - inversion Hb. reflexivity.
  - inversion Hb; subst.
    f_equal.
    + eapply sail_macro_hart_outcome_unique; eassumption.
    + eapply IH; eassumption.
Qed.
