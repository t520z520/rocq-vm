(** * Any two source schedules matched forward have the same Sail labels *)
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun MacroSchedule
  ScheduledOutcomeUniqueness MacroScheduleTwoWayReplay MacroScheduleReplayFixedRun.

Section SourceOutcomes.
Context {Source Memory : Type}.
Context (handle : effect_handler_on (ST.regstate * Memory)).
Context (admissible : macro_input -> ST.regstate -> Memory -> Prop).
Context (related : Source -> ST.regstate -> Memory -> Prop).
Context (source_step : macro_input -> Source -> HartOutcome -> Source -> Prop).

Theorem matching_source_schedules_agree_at_sail_endpoint
    initial inputs labels_a final_a labels_b final_b s mem :
  source_macro_sail_forward handle admissible related source_step ->
  source_outcome_schedule source_step initial inputs labels_a final_a ->
  source_outcome_schedule source_step initial inputs labels_b final_b ->
  related initial s mem ->
  labels_a = labels_b /\
  exists rounds sf mf,
    sail_macro_schedule handle admissible s mem inputs rounds sf mf /\
    sail_schedule_outcomes handle s mem inputs rounds labels_a /\
    related final_a sf mf /\ related final_b sf mf.
Proof.
  intros Hforward Ha Hb Hinitial.
  destruct (lift_source_outcome_schedule_to_sail handle admissible related source_step
    initial inputs labels_a final_a Hforward Ha s mem Hinitial)
    as (rounds & sf & mf & Hrun & Hlabels_a & Hfinal_a).
  destruct (relate_source_schedule_to_fixed_sail_run handle admissible related source_step
    admissible initial final_b s mem inputs labels_b rounds sf mf Hforward Hb Hinitial Hrun)
    as (Hlabels_b & Hfinal_b).
  split.
  - exact (sail_schedule_outcomes_unique handle s mem inputs rounds labels_a labels_b Hlabels_a Hlabels_b).
  - exists rounds, sf, mf.
    exact (conj Hrun (conj Hlabels_a (conj Hfinal_a Hfinal_b))).
Qed.
End SourceOutcomes.
