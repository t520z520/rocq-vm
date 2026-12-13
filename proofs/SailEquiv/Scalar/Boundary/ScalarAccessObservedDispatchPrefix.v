(** * Lightweight active-dispatch prefix for observed Sail macros *)
From Stdlib Require Import List.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome SailStepObservation ClockBridge SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessPmaRangeComposition ScalarAccessSampledActiveInversion.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.

Lemma scalar_active_dispatch_prefix_from_observed_body bcfg step_no exit_wait
    s mem irq irq_mem body body_mem observed t_irq t_active :
  let effects := sail_scalar_physical_effects bcfg in
  sail_run effects (Sail.update_mip tt) (s, mem) tt (irq, irq_mem) t_irq ->
  ST.register_lookup SailPostlude.sail_hart_state_reg irq = ST.HART_ACTIVE tt ->
  sail_run effects (Sail.run_hart_active step_no) (sample_retirement_state irq, irq_mem)
    observed (body, body_mem) t_active ->
  exists prefix, sail_run effects (sail_try_step_dispatch step_no exit_wait)
    (s, mem) observed (body, body_mem) prefix.
Proof.
  intros effects Hirq Hactive Hbody.
  destruct (SailPostlude.sail_read_reg_runs reject_effects irq sail_priv_reg) as (tp & Hp).
  destruct (sail_retire_gate_runs reject_effects irq (ST.register_lookup sail_priv_reg irq))
    as (tg & Hg).
  assert (Hactive_sample : ST.register_lookup SailPostlude.sail_hart_state_reg
      (sample_retirement_state irq) = ST.HART_ACTIVE tt).
  { now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (SailPostlude.sail_read_reg_runs reject_effects (sample_retirement_state irq)
    SailPostlude.sail_hart_state_reg) as (th & Hh).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    bcfg irq_mem _ _ _ _ _ _ Hp) as Hp_board.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    bcfg irq_mem _ _ _ _ _ _ Hg) as Hg_board.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    bcfg irq_mem _ _ _ _ _ _ Hh) as Hh_board.
  unfold sail_try_step_dispatch. eexists.
  eapply sail_run_bind.
  { eapply sail_run_bind; [exact Hirq|exact Hp_board]. }
  eapply sail_run_bind; [exact Hg_board|].
  eapply sail_run_bind.
  { eapply sail_run_bind; [|exact Hh_board].
    econstructor; [reflexivity|constructor]. }
  rewrite Hactive_sample. exact Hbody.
Qed.

(** A typed macro observation selects the actual active-run step, once the
    update_mip and dispatch prefix are supplied. This deliberately does not
    mention any source fetch or total-fetch theorem. *)
Theorem scalar_observed_active_run_step_eq
    bcfg step_no exit_wait tick
    (initial : ST.HartState) s mem irq waiting final final_mem trace observed t_irq :
  let effects := sail_scalar_physical_effects bcfg in
  sail_run effects (Sail.update_mip tt) (s, mem) tt (irq, mem) t_irq ->
  ST.register_lookup SailPostlude.sail_hart_state_reg irq = ST.HART_ACTIVE tt ->
  sail_macro_step effects step_no exit_wait tick s mem waiting final final_mem trace ->
  sail_macro_observation effects step_no exit_wait initial s mem waiting trace
    (observe_sail_macro_outcome initial exit_wait waiting observed) ->
  exists active_observed executed t_active,
    active_observed = observed /\
    sail_run effects (Sail.run_hart_active step_no)
      (sample_retirement_state irq, mem) active_observed executed t_active.
Proof.
  intros effects Hirq Hactive Hmacro Htyped.
  destruct (sail_macro_sampled_active_inversion bcfg step_no exit_wait tick
    s mem irq waiting final final_mem trace t_irq Hirq
    ltac:(now rewrite sample_retirement_lookup_other by reflexivity) Hmacro)
    as (actual_observed & actual_executed & actual_t & Hactive_run).
  destruct actual_executed as [active_regs active_mem].
  assert (Hprefix := scalar_active_dispatch_prefix_from_observed_body bcfg step_no
    exit_wait s mem irq mem active_regs active_mem
    actual_observed t_irq actual_t Hirq Hactive Hactive_run).
  destruct Hprefix as (prefix & Hcanonical).
  destruct Htyped as (_ & (typed_step & middle & before & after & Htyped_prefix & _ & Hlabel)).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Htyped_prefix Hcanonical)
    as (Hstep & _).
  assert (Hselected : actual_observed = observed).
  { exact (eq_trans (eq_sym Hstep) (eq_sym (f_equal smo_raw_step Hlabel))). }
  exists actual_observed, (active_regs, active_mem), actual_t.
  exact (conj Hselected Hactive_run).
Qed.
