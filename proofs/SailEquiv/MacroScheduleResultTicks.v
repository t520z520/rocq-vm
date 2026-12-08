(** * Relate actual round results to a per-boundary clock premise *)
From Stdlib Require Import List.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailRunDeterminism MacroSchedule.

Definition macro_input_ticks_at_result {B} (i : macro_input)
    (round : @sail_boundary B) : Prop :=
  let '(waiting, _, _, _) := round in input_tick i waiting = true.

Definition macro_input_ticks_for_runs {B}
    (handle : effect_handler_on (ST.regstate * B)) i s mem : Prop :=
  forall waiting sf mf trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting sf mf trace -> input_tick i waiting = true.

Theorem sail_macro_schedule_strengthen_with_result_ticks {B}
    (handle : effect_handler_on (ST.regstate * B)) admissible
    s mem inputs rounds sf mf :
  sail_macro_schedule handle admissible s mem inputs rounds sf mf ->
  Forall2 macro_input_ticks_at_result inputs rounds ->
  sail_macro_schedule handle
    (fun i r m => macro_input_ticks_for_runs handle i r m /\ admissible i r m)
    s mem inputs rounds sf mf.
Proof.
  induction 1 as [s mem |
    s mem i waiting si mi trace inputs rounds sf mf Hadmit Hrun Hrest IH];
    intro Hticks.
  - constructor.
  - inversion Hticks as [|i0 round0 inputs0 rounds0 Htick Htail]; subst.
    econstructor; [|exact Hrun|now apply IH].
    split; [|exact Hadmit].
    intros waiting' si' mi' trace' Hrun'.
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun' Hrun)
      as (-> & _ & _ & _).
    exact Htick.
Qed.
