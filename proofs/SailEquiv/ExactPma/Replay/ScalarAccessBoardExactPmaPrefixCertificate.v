(** * Relate the source replay prefix to the actual Sail prefix and suffix *)
From Stdlib Require Import List.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun RamWriteAdapter
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness ScheduledOutcomeSplit
  ScalarAccessBoardExactPmaSourceLabelledPrefixSafety.

Import ListNotations.

Lemma sail_schedule_terminal_prefix {B}
    (handle : effect_handler_on (ST.regstate * B)) admissible
    s b inputs rounds sf bf :
  sail_macro_schedule handle admissible s b inputs rounds sf bf ->
  sail_prefix_endpoint (length rounds) s b rounds = (sf, bf).
Proof.
  induction 1 as [s b | s b i w si bi tr inputs rounds sf bf Hadmit Hrun Htail IH].
  - reflexivity.
  - exact IH.
Qed.

Lemma sail_prefix_endpoint_firstn {B} n (s : ST.regstate) (b : B)
    (rounds : list (bool * ST.regstate * B * list SailEvent)) :
  sail_prefix_endpoint (length (firstn n rounds)) s b (firstn n rounds) =
  sail_prefix_endpoint n s b rounds.
Proof.
  revert s b rounds.
  induction n as [|n IH]; intros s b rounds; [reflexivity|].
  destruct rounds as [|[[[w si] bi] tr] rounds]; [reflexivity|].
  simpl. apply IH.
Qed.

Theorem sail_macro_schedule_split_at_prefix_endpoint {B}
    (handle : effect_handler_on (ST.regstate * B)) admissible
    s b inputs rounds sf bf labels n :
  sail_macro_schedule handle admissible s b inputs rounds sf bf ->
  sail_schedule_outcomes handle s b inputs rounds labels ->
  let '(sp, bp) := sail_prefix_endpoint n s b rounds in
  sail_macro_schedule handle admissible s b (firstn n inputs) (firstn n rounds) sp bp /\
  sail_schedule_outcomes handle s b (firstn n inputs) (firstn n rounds) (firstn n labels) /\
  sail_macro_schedule handle admissible sp bp (skipn n inputs) (skipn n rounds) sf bf /\
  sail_schedule_outcomes handle sp bp (skipn n inputs) (skipn n rounds) (skipn n labels).
Proof.
  intros Hschedule Hlabels.
  destruct (sail_macro_schedule_split_outcomes handle admissible s b inputs rounds sf bf labels
    Hschedule Hlabels n) as (sp & bp & Hpref & Hprelabels & Hsuf & Hsuflabels).
  pose proof (sail_schedule_terminal_prefix handle admissible _ _ _ _ _ _ Hpref) as Hendpoint.
  assert (Hcut : sail_prefix_endpoint n s b rounds = (sp, bp)).
  { exact (eq_trans (eq_sym (sail_prefix_endpoint_firstn n s b rounds)) Hendpoint). }
  rewrite Hcut. exact (conj Hpref (conj Hprelabels (conj Hsuf Hsuflabels))).
Qed.
