(** * Appending exact labelled schedules at a checked board boundary *)
From Stdlib Require Import List.
From RocqVM.ISA Require Import FloatOps Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro MacroSchedule
  ScheduledOutcomeUniqueness ScalarAccessBoardExactPmaSourceLabelledProjection.

Import ListNotations.

Lemma sail_macro_schedule_app_outcomes {B}
    (handle : effect_handler_on (ST.regstate * B)) admissible
    s b inputs rounds middle middle_mem prefix suffix_inputs suffix_rounds suffix :
  sail_macro_schedule handle admissible s b inputs rounds middle middle_mem ->
  sail_schedule_outcomes handle s b inputs rounds prefix ->
  sail_schedule_outcomes handle middle middle_mem suffix_inputs suffix_rounds suffix ->
  sail_schedule_outcomes handle s b (inputs ++ suffix_inputs) (rounds ++ suffix_rounds)
    (prefix ++ suffix).
Proof.
  intro Hschedule. revert prefix.
  induction Hschedule as [s b | s b i w si bi tr inputs rounds sf bf Hadmissible Hrun Htail IH];
    intros prefix Hprefix Hsuffix.
  - inversion Hprefix; subst. exact Hsuffix.
  - inversion Hprefix; subst. cbn [app].
    econstructor; [exact Hrun|eassumption|].
    eapply IH; eassumption.
Qed.

Lemma scalar_exact_board_source_labelled_schedule_app `{FloatOps}
    sys h labels middle hm suffix sysf hf :
  scalar_exact_board_source_labelled_schedule sys h labels middle hm ->
  scalar_exact_board_source_labelled_schedule middle hm suffix sysf hf ->
  scalar_exact_board_source_labelled_schedule sys h (labels ++ suffix) sysf hf.
Proof.
  intro Hprefix.
  induction Hprefix as [sys h | sys h observation sys1 h1 tail middle hm Hround Htail IH];
    intro Hsuffix.
  - exact Hsuffix.
  - cbn [app]. econstructor; [exact Hround|now apply IH].
Qed.
