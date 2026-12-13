(** * Determinism of finite generated Sail schedules *)
From Stdlib Require Import List.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailRunDeterminism MacroSchedule.

Import ListNotations.

Theorem sail_macro_schedule_deterministic {B}
    (handle : effect_handler_on (ST.regstate * B)) admissible_a admissible_b
    s b inputs boundaries_a end_a mem_a boundaries_b end_b mem_b :
  sail_macro_schedule handle admissible_a s b inputs boundaries_a end_a mem_a ->
  sail_macro_schedule handle admissible_b s b inputs boundaries_b end_b mem_b ->
  boundaries_a = boundaries_b /\ end_a = end_b /\ mem_a = mem_b.
Proof.
  intros Ha. revert boundaries_b end_b mem_b.
  induction Ha as [s b | s b i w si bi tr inputs boundaries sf bf _ Hstep _ IH];
    intros boundaries_b end_b mem_b Hb.
  - inversion Hb; subst. auto.
  - inversion Hb as [|s0 b0 i0 w0 si0 bi0 tr0 inputs0 boundaries0 sf0 bf0 _ Hstep0 Htail0];
      subst.
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hstep Hstep0)
      as (-> & -> & -> & ->).
    destruct (IH _ _ _ Htail0) as (-> & -> & ->). auto.
Qed.
