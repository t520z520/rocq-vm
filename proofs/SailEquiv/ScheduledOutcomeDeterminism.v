(** * Fixed inputs determine exact generated rounds and architectural labels *)
From Stdlib Require Import List.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailRunDeterminism BoundaryOutcomeAgreement ScheduledOutcomeUniqueness.

Theorem sail_schedule_outcomes_deterministic {B}
    (handle : effect_handler_on (ST.regstate * B))
    s b inputs rounds_a labels_a rounds_b labels_b :
  sail_schedule_outcomes handle s b inputs rounds_a labels_a ->
  sail_schedule_outcomes handle s b inputs rounds_b labels_b ->
  rounds_a = rounds_b /\ labels_a = labels_b.
Proof.
  intro Ha. revert rounds_b labels_b.
  induction Ha as [s b | s b i w si bi tr inputs rounds label labels Hstep Hlabel Htail IH];
    intros rounds_b labels_b Hb.
  - inversion Hb. now split.
  - inversion Hb as [|s0 b0 i0 w0 si0 bi0 tr0 inputs0 rounds0 label0 labels0 Hrun Hobs Hrest].
    subst.
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hstep Hrun)
      as (-> & -> & -> & ->).
    assert (Hsame : label = label0).
    { eapply sail_macro_hart_outcome_unique; eassumption. }
    destruct (IH _ _ Hrest) as (-> & ->).
    now subst label0.
Qed.
