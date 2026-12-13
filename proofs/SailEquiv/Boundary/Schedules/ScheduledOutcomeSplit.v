(** * Split a labelled Sail schedule at a shared physical boundary *)
From Stdlib Require Import List.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun MacroSchedule
  ScheduledOutcomeUniqueness.

Import ListNotations.

Theorem sail_macro_schedule_split_outcomes {B}
    (handle : effect_handler_on (ST.regstate * B)) admissible
    s b inputs rounds sf bf outcomes :
  sail_macro_schedule handle admissible s b inputs rounds sf bf ->
  sail_schedule_outcomes handle s b inputs rounds outcomes ->
  forall n,
    exists sp bp,
      sail_macro_schedule handle admissible s b (firstn n inputs) (firstn n rounds) sp bp /\
      sail_schedule_outcomes handle s b
        (firstn n inputs) (firstn n rounds) (firstn n outcomes) /\
      sail_macro_schedule handle admissible sp bp (skipn n inputs) (skipn n rounds) sf bf /\
      sail_schedule_outcomes handle sp bp
        (skipn n inputs) (skipn n rounds) (skipn n outcomes).
Proof.
  intro Hschedule. revert outcomes.
  induction Hschedule as [s b | s b i w si bi tr inputs rounds sf bf Hadmit Hrun Htail IH];
    intros outcomes Houtcomes n.
  - inversion Houtcomes; subst.
    exists s, b. destruct n; simpl; repeat split; constructor.
  - inversion Houtcomes; subst.
    destruct n as [|n]; simpl.
    + exists s, b. split; [constructor|]. split; [constructor|].
      split; [econstructor; eassumption|exact Houtcomes].
    + destruct (IH _ ltac:(eassumption) n) as (sp & bp & Hprefix & Hprelabels & Hsuffix & Hpostlabels).
      exists sp, bp. split; [econstructor; eassumption|].
      split; [econstructor; eassumption|now split].
Qed.
