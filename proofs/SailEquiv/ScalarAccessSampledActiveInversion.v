(** * Recover the actual active run inside the scheduled macro step *)
From Stdlib Require Import List ZArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailPostlude ClockBridge SailScalarPhysicalBus
  ScalarAccessPmaRangeComposition ScalarAccessReadRunInversion.

Local Lemma scalar_run_bind_associate {S A B C} (handle : effect_handler_on S)
    (first : ST.M A) (next : A -> ST.M B) (last : B -> ST.M C) s result final trace :
  sail_run handle (ST.Defs.bind (ST.Defs.bind first next) last) s result final trace ->
  sail_run handle (ST.Defs.bind first (fun a => ST.Defs.bind (next a) last)) s result final trace.
Proof.
  intro Hrun.
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrun)
    as (s2 & b & t12 & t3 & Hfirst_two & Hlast & ->).
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hfirst_two)
    as (s1 & a & t1 & t2 & Hfirst & Hnext & ->).
  rewrite <- app_assoc.
  eapply sail_run_bind; [exact Hfirst|].
  eapply sail_run_bind; eassumption.
Qed.

Local Ltac scalar_invert_known_bind Hrun Hknown :=
  repeat lazymatch type of Hrun with
  | sail_run _ (ST.Defs.bind (ST.Defs.bind _ _) _) _ _ _ _ =>
      apply scalar_run_bind_associate in Hrun
  end;
  let mid := fresh "mid" in
  let value := fresh "value" in
  let head := fresh "head" in
  let tail := fresh "tail" in
  let Hactual := fresh "Hactual" in
  let Hnext := fresh "Hnext" in
  let Hv := fresh "Hv" in
  let Hmid := fresh "Hmid" in
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrun)
    as (mid & value & head & tail & Hactual & Hnext & _);
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hknown)
    as (Hv & Hmid & _);
  subst value mid;
  clear Hrun Hactual;
  rename Hnext into Hrun;
  cbn beta iota zeta in Hrun.

Theorem sail_macro_sampled_active_inversion board step_no exit_wait tick
    s mem s_irq waiting s' mem' trace t_irq :
  let handle := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state s_irq in
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) t_irq ->
  ST.register_lookup sail_hart_state_reg sampled = ST.HART_ACTIVE tt ->
  sail_macro_step handle step_no exit_wait tick s mem waiting s' mem' trace ->
  exists observed executed t_active,
    sail_run handle (Sail.run_hart_active step_no)
      (sampled, mem) observed executed t_active.
Proof.
  intros handle sampled Hirq Hactive Hmacro.
  unfold sail_macro_step, sail_macro_program in Hmacro.
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hmacro)
    as (after_step & result & tstep & tclock & Hstep & _).
  unfold Sail.try_step in Hstep.
  cbn [Sail.ext_pre_step_hook] in Hstep.
  unfold ST.Defs.bind0 in Hstep.
  scalar_invert_known_bind Hstep Hirq.
  assert (Hpriv : exists tr, sail_run handle (ST.Defs.read_reg sail_priv_reg)
    (s_irq, mem) (ST.register_lookup sail_priv_reg s_irq) (s_irq, mem) tr).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpriv as [tpriv Hpriv].
  scalar_invert_known_bind Hstep Hpriv.
  destruct (sail_retire_gate_runs reject_effects s_irq (ST.register_lookup sail_priv_reg s_irq))
    as [tgate Hgate].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hgate) as Hgate_run.
  scalar_invert_known_bind Hstep Hgate_run.
  assert (Hwrite : exists tr, sail_run handle
    (ST.Defs.write_reg sail_minstret_increment_reg
      (retire_gate s_irq (ST.register_lookup sail_priv_reg s_irq)))
    (s_irq, mem) tt (sampled, mem) tr).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hwrite as [twrite Hwrite].
  scalar_invert_known_bind Hstep Hwrite.
  assert (Hstatus : exists tr, sail_run handle (ST.Defs.read_reg sail_hart_state_reg)
    (sampled, mem) (ST.HART_ACTIVE tt) (sampled, mem) tr).
  { eexists. econstructor; [exact (f_equal (fun v => Some (v, (sampled, mem))) Hactive)|constructor]. }
  destruct Hstatus as [tstatus Hstatus].
  scalar_invert_known_bind Hstep Hstatus.
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hstep)
    as (executed & observed & t_active & t_post & Hrun & _).
  exists observed, executed, t_active. exact Hrun.
Qed.
