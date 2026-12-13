(** * Relate a source execution to the endpoint of a fixed generated run *)
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun MacroSchedule
  SeqMacroOutcome ScheduledOutcomeUniqueness SailScheduleDeterminism
  MacroScheduleTwoWayReplay.

Section FixedRun.
Context {Source Memory : Type}.
Context (handle : effect_handler_on (ST.regstate * Memory)).
Context (admissible : macro_input -> ST.regstate -> Memory -> Prop).
Context (related : Source -> ST.regstate -> Memory -> Prop).
Context (source_step : macro_input -> Source -> HartOutcome -> Source -> Prop).

Theorem relate_source_schedule_to_fixed_sail_run
    admitted source final s mem inputs labels rounds sf mf :
  source_macro_sail_forward handle admissible related source_step ->
  source_outcome_schedule source_step source inputs labels final ->
  related source s mem ->
  sail_macro_schedule handle admitted s mem inputs rounds sf mf ->
  sail_schedule_outcomes handle s mem inputs rounds labels /\ related final sf mf.
Proof.
  intros Hforward Hsource Hinitial Hfixed.
  destruct (lift_source_outcome_schedule_to_sail handle admissible related source_step
    source inputs labels final Hforward Hsource s mem Hinitial)
    as (replay & replay_state & replay_memory & Hreplay & Hlabels & Hfinal).
  destruct (sail_macro_schedule_deterministic handle admissible admitted
    s mem inputs replay replay_state replay_memory rounds sf mf Hreplay Hfixed)
    as (-> & -> & ->).
  exact (conj Hlabels Hfinal).
Qed.
End FixedRun.
