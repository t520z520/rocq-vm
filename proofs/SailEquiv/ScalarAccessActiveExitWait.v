(** * Changing the WFI-exit input of a generated step that dispatches as active *)
From Stdlib Require Import List ZArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailRunBindInversion SailMacro SailStepObservation SailMacroOutcome BoundaryOutcomeAgreement
  SailScalarPhysicalBus SailPhysicalBus
  ScalarAccessPmaRangeComposition ClockBridge.
From RocqVMProofs.SailEquiv Require SailPostlude.

Definition sail_try_step_status_prefix : ST.M ST.HartState :=
  ST.Defs.bind (ST.Defs.bind0 (Sail.update_mip tt)
    (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))) (fun priv =>
  ST.Defs.bind (Sail.should_inc_minstret priv) (fun inc =>
  ST.Defs.bind0 (ST.Defs.write_reg (ST.R_bool ST.minstret_increment) inc)
    (ST.Defs.read_reg (ST.R_HartState ST.hart_state)))).

Lemma sail_try_step_active_exit_wait_irrelevant {B}
    (handle : effect_handler_on (ST.regstate * B)) step_no exit_a exit_b
    s mem sampled sampled_mem prefix waiting final final_mem trace :
  sail_run handle sail_try_step_status_prefix
    (s, mem) (ST.HART_ACTIVE tt) (sampled, sampled_mem) prefix ->
  sail_run handle (Sail.try_step step_no exit_a)
    (s, mem) waiting (final, final_mem) trace ->
  sail_run handle (Sail.try_step step_no exit_b)
    (s, mem) waiting (final, final_mem) trace.
Proof.
  intros Hactive Hrun.
  unfold Sail.try_step, Sail.ext_pre_step_hook in *.
  cbn beta iota zeta in *.
  apply sail_run_bind_decompose in Hrun
    as (priv & privileged & tpriv & tail & Hpriv & Hrun & ->).
  apply sail_run_bind_decompose in Hrun
    as (inc & counted & tcount & tail_count & Hcount & Hrun & ->).
  apply sail_run_bind_decompose in Hrun
    as (status & initial & tinit & tail_init & Hstatus & Hrun & ->).
  assert (Hprefix : sail_run handle sail_try_step_status_prefix
    (s, mem) status initial (tpriv ++ tcount ++ tinit)).
  { unfold sail_try_step_status_prefix.
    eapply sail_run_bind; [exact Hpriv|].
    eapply sail_run_bind; eassumption. }
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hprefix Hactive)
    as (-> & _ & _).
  eapply sail_run_bind; [exact Hpriv|].
  eapply sail_run_bind; [exact Hcount|].
  eapply sail_run_bind; eassumption.
Qed.

Theorem sail_macro_active_exit_wait_irrelevant {B}
    (handle : effect_handler_on (ST.regstate * B)) step_no exit_a exit_b tick
    s mem sampled sampled_mem prefix waiting final final_mem trace :
  sail_run handle sail_try_step_status_prefix
    (s, mem) (ST.HART_ACTIVE tt) (sampled, sampled_mem) prefix ->
  sail_macro_step handle step_no exit_a tick s mem waiting final final_mem trace ->
  sail_macro_step handle step_no exit_b tick s mem waiting final final_mem trace.
Proof.
  intros Hactive Hrun.
  unfold sail_macro_step, sail_macro_program in *.
  apply sail_run_bind_decompose in Hrun
    as (result & stopped & tstep & tclock & Hstep & Hclock & ->).
  destruct stopped as [stopped mem_stopped].
  eapply sail_run_bind; [|exact Hclock].
  eapply sail_try_step_active_exit_wait_irrelevant; eassumption.
Qed.

Lemma sail_scalar_active_status_prefix board s mem s_irq irq_mem irq_trace :
  let handle := sail_scalar_physical_effects board in
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, irq_mem) irq_trace ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  exists trace, sail_run handle sail_try_step_status_prefix
    (s, mem) (ST.HART_ACTIVE tt) (sample_retirement_state s_irq, irq_mem) trace.
Proof.
  intros handle Hirq Hactive.
  destruct (SailPostlude.sail_read_reg_runs reject_effects s_irq sail_priv_reg) as [tp Hp].
  destruct (sail_retire_gate_runs reject_effects s_irq (ST.register_lookup sail_priv_reg s_irq))
    as [tg Hg].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board irq_mem _ _ _ _ _ _ Hp) as Hp_board.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board irq_mem _ _ _ _ _ _ Hg) as Hg_board.
  assert (Hsample_active :
    ST.register_lookup SailPostlude.sail_hart_state_reg (sample_retirement_state s_irq) =
      ST.HART_ACTIVE tt).
  { now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (SailPostlude.sail_read_reg_runs reject_effects (sample_retirement_state s_irq)
    SailPostlude.sail_hart_state_reg) as [th Hread].
  rewrite Hsample_active in Hread.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board irq_mem _ _ _ _ _ _ Hread) as Hread_board.
  unfold sail_try_step_status_prefix.
  eexists.
  eapply sail_run_bind.
  { unfold ST.Defs.bind0. eapply sail_run_bind; [exact Hirq|exact Hp_board]. }
  eapply sail_run_bind; [exact Hg_board|].
  unfold ST.Defs.bind0. eapply sail_run_bind; [|exact Hread_board].
  econstructor; [reflexivity|constructor].
Qed.

Lemma sail_try_step_active_dispatch_exit_wait_irrelevant {B}
    (handle : effect_handler_on (ST.regstate * B)) step_no exit_a exit_b
    s mem sampled sampled_mem prefix step endpoint trace :
  sail_run handle sail_try_step_status_prefix
    (s, mem) (ST.HART_ACTIVE tt) (sampled, sampled_mem) prefix ->
  sail_run handle (sail_try_step_dispatch step_no exit_a) (s, mem) step endpoint trace ->
  sail_run handle (sail_try_step_dispatch step_no exit_b) (s, mem) step endpoint trace.
Proof.
  intros Hactive Hrun.
  unfold sail_try_step_dispatch in *.
  apply sail_run_bind_decompose in Hrun
    as (priv & privileged & tpriv & tail & Hpriv & Hrun & ->).
  apply sail_run_bind_decompose in Hrun
    as (inc & counted & tcount & tail_count & Hcount & Hrun & ->).
  apply sail_run_bind_decompose in Hrun
    as (status & initial & tinit & tail_init & Hstatus & Hrun & ->).
  assert (Hprefix : sail_run handle sail_try_step_status_prefix
    (s, mem) status initial (tpriv ++ tcount ++ tinit)).
  { unfold sail_try_step_status_prefix.
    eapply sail_run_bind; [exact Hpriv|].
    eapply sail_run_bind; eassumption. }
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hprefix Hactive)
    as (-> & _ & _).
  eapply sail_run_bind; [exact Hpriv|].
  eapply sail_run_bind; [exact Hcount|].
  eapply sail_run_bind; eassumption.
Qed.

Theorem sail_macro_active_hart_outcome_exit_wait_irrelevant {B}
    (handle : effect_handler_on (ST.regstate * B)) step_no exit_a exit_b
    s mem sampled sampled_mem prefix waiting trace outcome :
  sail_run handle sail_try_step_status_prefix
    (s, mem) (ST.HART_ACTIVE tt) (sampled, sampled_mem) prefix ->
  sail_macro_observes_hart_outcome handle step_no exit_a s mem waiting trace outcome ->
  sail_macro_observes_hart_outcome handle step_no exit_b s mem waiting trace outcome.
Proof.
  intros Hactive (obs & [Hinitial (step & endpoint & before & after & Hrun & Htrace & ->)] & Hlabel).
  unfold sail_macro_observes_hart_outcome.
  eexists (observe_sail_macro_outcome _ exit_b waiting step).
  split; [|exact Hlabel].
  split; [exact Hinitial|].
  exists step, endpoint, before, after.
  split; [|exact (conj Htrace eq_refl)].
  eapply sail_try_step_active_dispatch_exit_wait_irrelevant; eassumption.
Qed.

Lemma observe_sail_macro_outcome_active_exit_wait_irrelevant exit_a exit_b waiting step :
  observe_sail_macro_outcome (ST.HART_ACTIVE tt) exit_a waiting step =
  observe_sail_macro_outcome (ST.HART_ACTIVE tt) exit_b waiting step.
Proof.
  destruct step; reflexivity.
Qed.

Theorem sail_macro_active_full_observation_exit_wait_irrelevant {B}
    (handle : effect_handler_on (ST.regstate * B)) step_no exit_a exit_b
    s mem sampled sampled_mem prefix waiting trace observation :
  sail_run handle sail_try_step_status_prefix
    (s, mem) (ST.HART_ACTIVE tt) (sampled, sampled_mem) prefix ->
  sail_macro_observation handle step_no exit_a (ST.HART_ACTIVE tt)
    s mem waiting trace observation ->
  sail_macro_observation handle step_no exit_b (ST.HART_ACTIVE tt)
    s mem waiting trace observation.
Proof.
  intros Hactive [Hinitial (step & endpoint & before & after & Hrun & Htrace & ->)].
  split; [exact Hinitial|].
  exists step, endpoint, before, after.
  split.
  - eapply sail_try_step_active_dispatch_exit_wait_irrelevant; eassumption.
  - split; [exact Htrace|apply observe_sail_macro_outcome_active_exit_wait_irrelevant].
Qed.
