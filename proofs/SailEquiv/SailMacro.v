From Stdlib Require Import ZArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun.

(* Clock scheduling is an explicit part of the correspondence. The caller
   supplies the policy; this definition does not claim that every successful
   try_step ticks, or that its bool is a retirement indicator. *)
Definition sail_macro_program (step_no : Z) (exit_wait : bool)
    (tick_after : bool -> bool) : ST.M bool :=
  ST.Defs.bind (Sail.try_step step_no exit_wait) (fun waiting =>
    if tick_after waiting then
      ST.Defs.bind (Sail.tick_clock tt) (fun _ => ST.returnM waiting)
    else ST.returnM waiting).

Definition sail_macro_step {B}
    (handle : effect_handler_on (ST.regstate * B))
    (step_no : Z) (exit_wait : bool) (tick_after : bool -> bool)
    (s : ST.regstate) (b : B) (waiting : bool) (s' : ST.regstate) (b' : B) tr : Prop :=
  sail_run handle (sail_macro_program step_no exit_wait tick_after)
    (s, b) waiting (s', b') tr.
