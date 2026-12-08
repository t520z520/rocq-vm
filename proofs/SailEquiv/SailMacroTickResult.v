(** * A generated round samples the clock policy only at its waiting result *)
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailRunBindInversion SailMacro.

Local Lemma return_run_result {S A} (handle : effect_handler_on S) middle
    (expected result : A) final trace :
  sail_run handle (ST.returnM expected) middle result final trace ->
  result = expected.
Proof.
  intro Hrun.
  exact (proj1 (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun
    (@SailRunRet S handle A expected middle))).
Qed.

Theorem sail_macro_step_preserves_policy_at_result {B}
    (handle : effect_handler_on (ST.regstate * B)) step_no exit before after
    s mem waiting sf mf trace :
  before waiting = after waiting ->
  sail_macro_step handle step_no exit before s mem waiting sf mf trace ->
  sail_macro_step handle step_no exit after s mem waiting sf mf trace.
Proof.
  intros Htick Hrun. unfold sail_macro_step, sail_macro_program in *.
  destruct (sail_run_bind_decompose _ _ _ _ _ _ _ Hrun)
    as (result & middle & head & tail & Hstep & Hclock & ->).
  assert (Hresult : waiting = result).
  { destruct (before result) eqn:Hpolicy.
    - destruct (sail_run_bind_decompose _ _ _ _ _ _ _ Hclock)
        as (u & ticked & clock_trace & return_trace & _ & Hreturn & _).
      eapply return_run_result. exact Hreturn.
    - eapply return_run_result. exact Hclock. }
  subst result.
  eapply sail_run_bind; [exact Hstep|].
  now rewrite <- Htick.
Qed.
