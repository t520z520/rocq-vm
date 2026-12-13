From Stdlib Require Import List ZArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailMacro SailRunBindInversion.

Import ListNotations.

(* The prefix is the actual generated step up to, and including, selection
   and execution of the active or waiting hart branch. *)
Definition sail_try_step_dispatch step_no exit_wait : ST.M ST.Step :=
  ST.Defs.bind (ST.Defs.bind0 (Sail.update_mip tt)
    (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))) (fun priv =>
  ST.Defs.bind (Sail.should_inc_minstret priv) (fun inc =>
  ST.Defs.bind
    (ST.Defs.bind0 (ST.Defs.write_reg (ST.R_bool ST.minstret_increment) inc)
      (ST.Defs.read_reg (ST.R_HartState ST.hart_state))) (fun initial =>
    match initial with
    | ST.HART_WAITING (reason, info) =>
        Sail.run_hart_waiting step_no reason info exit_wait
    | ST.HART_ACTIVE tt => Sail.run_hart_active step_no
    end))).

Lemma sail_try_step_dispatch_from_run {B}
    (handle : effect_handler_on (ST.regstate * B)) step_no exit_wait
    s b w s' b' trace :
  sail_run handle (Sail.try_step step_no exit_wait) (s, b) w (s', b') trace ->
  exists step middle before after,
    sail_run handle (sail_try_step_dispatch step_no exit_wait)
      (s, b) step middle before /\
    trace = before ++ after.
Proof.
  intro Hrun. unfold Sail.try_step, Sail.ext_pre_step_hook in Hrun.
  cbn beta iota zeta in Hrun.
  apply sail_run_bind_decompose in Hrun
    as (priv & sp & t_priv & remaining & Hpriv & Hrun & Htrace).
  apply sail_run_bind_decompose in Hrun
    as (inc & sc & t_counter & remaining' & Hcounter & Hrun & Htrace').
  apply sail_run_bind_decompose in Hrun
    as (initial & si & t_init & remaining'' & Hinitial & Hrun & Htrace'').
  apply sail_run_bind_decompose in Hrun
    as (step & middle & t_body & tail & Hbody & _ & Hbody_trace).
  exists step, middle, (t_priv ++ t_counter ++ t_init ++ t_body), tail.
  split.
  - unfold sail_try_step_dispatch.
    eapply sail_run_bind; [exact Hpriv |].
    eapply sail_run_bind; [exact Hcounter |].
    eapply sail_run_bind; eassumption.
  - subst. now repeat rewrite app_assoc.
Qed.

Lemma sail_macro_step_dispatch_from_run {B}
    (handle : effect_handler_on (ST.regstate * B)) step_no exit_wait tick
    s b w s' b' trace :
  sail_macro_step handle step_no exit_wait tick s b w s' b' trace ->
  exists step middle before after,
    sail_run handle (sail_try_step_dispatch step_no exit_wait)
      (s, b) step middle before /\
    trace = before ++ after.
Proof.
  intro Hrun. unfold sail_macro_step, sail_macro_program in Hrun.
  apply sail_run_bind_decompose in Hrun
    as (waiting & pre_tick & t_step & t_tick & Hstep & _ & Htrace).
  destruct pre_tick as [s_before_clock b_before_clock].
  apply sail_try_step_dispatch_from_run in Hstep
    as (step & middle & before & after & Hdispatch & Hsteps).
  exists step, middle, before, (after ++ t_tick). split; [exact Hdispatch |].
  now rewrite Htrace, Hsteps, app_assoc.
Qed.
