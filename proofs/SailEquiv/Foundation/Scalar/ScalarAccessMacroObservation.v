(** * The actual decoded outcome of an active scalar-board macro *)
From Stdlib Require Import List ZArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailStepObservation SailMacroOutcome BoundaryOutcomeAgreement SailScalarPhysicalBus
  ScalarAccessPmaRangeComposition ClockBridge.
From RocqVMProofs.SailEquiv Require SailPostlude.

Theorem sail_scalar_macro_observes_active cfg step_no exit_wait tick
    s mem s_irq irq_mem s_body body_mem final final_mem step waiting ti tb trace outcome :
  let handle := sail_scalar_physical_effects cfg in
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, irq_mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.run_hart_active step_no) (sample_retirement_state s_irq, irq_mem)
    step (s_body, body_mem) tb ->
  sail_macro_step handle step_no exit_wait tick s mem waiting final final_mem trace ->
  sail_architectural_outcome (ST.register_lookup SailPostlude.sail_hart_state_reg s) step = Some outcome ->
  sail_macro_observes_hart_outcome handle step_no exit_wait s mem waiting trace outcome.
Proof.
  intros handle Hirq Hactive Hbody Hmacro Houtcome.
  destruct (SailPostlude.sail_read_reg_runs reject_effects s_irq sail_priv_reg) as [tp Hp].
  destruct (sail_retire_gate_runs reject_effects s_irq (ST.register_lookup sail_priv_reg s_irq))
    as [tg Hg].
  assert (Hactive_sample : ST.register_lookup SailPostlude.sail_hart_state_reg
      (sample_retirement_state s_irq) = ST.HART_ACTIVE tt).
  { now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (SailPostlude.sail_read_reg_runs reject_effects (sample_retirement_state s_irq)
    SailPostlude.sail_hart_state_reg) as [th Hh].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    cfg irq_mem _ _ _ _ _ _ Hp) as Hp_board.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    cfg irq_mem _ _ _ _ _ _ Hg) as Hg_board.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    cfg irq_mem _ _ _ _ _ _ Hh) as Hh_board.
  assert (Hknown : exists prefix,
      sail_run handle (sail_try_step_dispatch step_no exit_wait) (s, mem)
        step (s_body, body_mem) prefix).
  { unfold sail_try_step_dispatch. eexists.
    eapply sail_run_bind.
    { eapply sail_run_bind; [exact Hirq | exact Hp_board]. }
    eapply sail_run_bind; [exact Hg_board |].
    eapply sail_run_bind.
    { eapply sail_run_bind; [|exact Hh_board].
      econstructor; [reflexivity | constructor]. }
    rewrite Hactive_sample. exact Hbody. }
  destruct Hknown as [known_prefix Hknown].
  destruct (sail_macro_step_dispatch_from_run handle step_no exit_wait tick
    s mem waiting final final_mem trace Hmacro) as (step' & middle & before & after & Hprefix & Hevents).
  pose proof (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hknown Hprefix) as (Hstep & _ & _).
  subst step'. unfold sail_macro_observes_hart_outcome.
  exists (observe_sail_macro_outcome (ST.register_lookup SailPostlude.sail_hart_state_reg s)
    exit_wait waiting step).
  split.
  - split; [reflexivity |]. exists step, middle, before, after. auto.
  - exact Houtcome.
Qed.
