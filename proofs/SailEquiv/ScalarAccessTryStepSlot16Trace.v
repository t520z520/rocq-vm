(** * Slot 16 event safety for the successful try_step prelude and postlude *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro PCBridge ClockBridge TryStepSuccess SailScalarPhysicalBus
  ScalarAccessRetiredMacro ScalarAccessPmpSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Ltac reduce_fragment :=
  cbn [run_sail with_registers ST.Defs.bind ST.Defs.bind0 ST.Interface.iMon_bind
       ST.Defs.and_boolM ST.Defs.or_boolM ST.Defs.returnm ST.returnM
       ST.Defs.read_reg ST.Defs.write_reg ST.not negb].

Local Lemma sail_read_reg_runs_safe fallback s r :
  exists tr, sail_run (with_registers fallback) (ST.Defs.read_reg r)
    s (ST.register_lookup r s) s tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  eexists. split; [eapply run_sail_sound with (fuel := 2%nat); reduce_fragment; reflexivity|repeat constructor].
Qed.

Local Lemma sail_dispatch_events_runs_safe fallback s :
  exists tr, sail_run (with_registers fallback) (Sail.dispatch_events tt)
    s tt s tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  eexists. split.
  - eapply run_sail_sound with (fuel := 2%nat). unfold Sail.dispatch_events. reduce_fragment. reflexivity.
  - repeat constructor.
Qed.

Local Lemma sail_clear_written_event_index_runs_safe fallback s :
  exists tr, sail_run (with_registers fallback) (Sail.clear_written_event_index tt)
    s tt (ST.register_set SailPostlude.sail_written_event_index_reg None s) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  eexists. split.
  - eapply run_sail_sound with (fuel := 2%nat). unfold Sail.clear_written_event_index. reduce_fragment. reflexivity.
  - repeat constructor.
Qed.

Local Lemma sail_retire_gate_runs_safe fallback s p :
  exists tr, sail_run (with_registers fallback) (Sail.should_inc_minstret p)
    s (retire_gate s p) s tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  unfold retire_gate, sail_mcountinhibit_reg.
  destruct (@eq_vec 1 (Sail._get_Counterin_IR (ST.register_lookup (ST.R_bitvector_32 ST.mcountinhibit) s))
    ('b"0")) eqn:Hi.
  all: eexists; split; [eapply run_sail_sound with (fuel := 8%nat);
    unfold Sail.should_inc_minstret; reduce_fragment;
    rewrite ?Hi; reduce_fragment; reflexivity | repeat constructor].
Qed.

Local Lemma sail_retire_counter_enabled_exact_safe fallback retired s :
  exists tr, sail_run (with_registers fallback) (sail_retire_counter_enabled retired)
    s (retired && ST.register_lookup sail_minstret_increment_reg s)%bool s tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  destruct retired.
  all: eexists; split; [eapply run_sail_sound with (fuel := 3%nat);
    unfold sail_retire_counter_enabled; reduce_fragment; reflexivity | repeat constructor].
Qed.

Local Lemma sail_retire_counter_write_exact_safe fallback retired s :
  exists tr, sail_run (with_registers fallback)
    (sail_retire_counter_write (retired && ST.register_lookup sail_minstret_increment_reg s)%bool)
    s tt (retire_counter_state retired s) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  unfold retire_counter_state. destruct (_ && _)%bool.
  all: eexists; split; [eapply run_sail_sound with (fuel := 4%nat);
    unfold sail_retire_counter_write; reduce_fragment; rewrite ?ClockBridge.add_one; reflexivity | repeat constructor].
Qed.

Local Lemma sail_tick_pc_runs_safe fallback s :
  exists tr, sail_run (with_registers fallback) (Sail.tick_pc tt)
    s tt (put_sail_pc s (sail_nextpc s)) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  eexists. split.
  - do 3 (econstructor; [reflexivity |]). constructor.
  - repeat constructor.
Qed.

Local Lemma sail_check_active_retirement_safe fallback s priv reentrant :
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  exists tr, sail_run (with_registers fallback) (SailPostlude.sail_check_active_retirement priv reentrant)
    s tt s tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intro Hactive. unfold SailPostlude.sail_check_active_retirement.
  destruct (sail_read_reg_runs_safe fallback s SailPostlude.sail_hart_state_reg) as (tr & Hread & Hsafe).
  exists (tr ++ []). split.
  - eapply sail_run_bind; [exact Hread|].
    rewrite Hactive, SailPostlude.sail_match_icount_triggers_disabled. constructor.
  - now rewrite app_nil_r.
Qed.

Local Lemma sail_update_triggers_disabled_safe fallback s :
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None ->
  exists tr, sail_run (with_registers fallback) (Sail.update_triggers tt)
    s tt s tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intro Hnone. unfold Sail.update_triggers. rewrite SailPostlude.sail_sdtrig_disabled.
  destruct (sail_read_reg_runs_safe fallback s SailPostlude.sail_written_trigger_index_reg)
    as (tr & Hread & Hsafe).
  exists (tr ++ []). split.
  - eapply sail_run_bind with (tr1 := []) (tr2 := tr ++ []).
    { exact (@SailRunRet ST.regstate (with_registers fallback) bool false s). }
    cbn beta iota.
    eapply sail_run_bind with (tr1 := tr) (tr2 := []); [exact Hread|].
    rewrite Hnone.
    cbn [Sail.is_none ST.Defs.assert_exp ST.Defs.bind ST.Defs.returnm ST.returnM].
    constructor.
  - now rewrite app_nil_r.
Qed.

Theorem sail_try_step_success_from_hart_state_slot16_safe {B} (fallback : effect_handler_on (ST.regstate * B))
    step_no exit_wait s b s_irq b_irq s_body b_body initial info ti tb :
  sail_run (with_registers_and_bus fallback) (Sail.update_mip tt) (s, b) tt (s_irq, b_irq) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = initial ->
  sail_run (with_registers_and_bus fallback)
    (match initial with
     | ST.HART_ACTIVE tt => Sail.run_hart_active step_no
     | ST.HART_WAITING (reason, wait_info) => Sail.run_hart_waiting step_no reason wait_info exit_wait
     end)
    (sample_retirement_state s_irq, b_irq)
    (ST.Step_Execute (ST.Retire_Success tt, info)) (s_body, b_body) tb ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None ->
  Forall scalar_pmp_slot16_event_safe ti ->
  Forall scalar_pmp_slot16_event_safe tb ->
  exists tr, sail_run (with_registers_and_bus fallback) (Sail.try_step step_no exit_wait)
    (s, b) false (successful_try_step_state s_body, b_body) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros Hirq Hinitial Hbody Hafter Hno_trigger Hsafe_i Hsafe_b.
  set (s_pc := put_sail_pc s_body (sail_nextpc s_body)).
  set (s_ret := retire_counter_state true s_pc).
  assert (Hno_ret : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_ret = None).
  { unfold s_ret, s_pc, put_sail_pc.
    now rewrite retire_counter_lookup_other, register_lookup_set_other by reflexivity. }
  destruct (sail_read_reg_runs_safe reject_effects s_irq sail_priv_reg) as (tp & Hp & Hsafe_tp).
  destruct (sail_retire_gate_runs_safe reject_effects s_irq (ST.register_lookup sail_priv_reg s_irq)) as (tg & Hg & Hsafe_tg).
  set (s_sample := sample_retirement_state s_irq) in *.
  assert (Hinitial_sample : ST.register_lookup SailPostlude.sail_hart_state_reg s_sample = initial).
  { unfold s_sample. now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (sail_read_reg_runs_safe reject_effects s_sample SailPostlude.sail_hart_state_reg)
    as (th & Hh & Hsafe_th).
  destruct (sail_check_active_retirement_safe reject_effects s_body
    (ST.instr_info_fetch_privilege info) (ST.instr_info_fetch_trigger_reentrance info) Hafter)
    as (tc & Hcheck & Hsafe_tc).
  destruct (sail_read_reg_runs_safe reject_effects s_body SailPostlude.sail_hart_state_reg)
    as (th' & Hh' & Hsafe_th').
  destruct (sail_tick_pc_runs_safe reject_effects s_body) as (tpc & Hpc & Hsafe_tpc).
  destruct (sail_retire_counter_enabled_exact_safe reject_effects true s_pc) as (te & He & Hsafe_te).
  destruct (sail_retire_counter_write_exact_safe reject_effects true s_pc) as (trr & Hret & Hsafe_trr).
  destruct (sail_dispatch_events_runs_safe reject_effects s_ret) as (td & Hdisp & Hsafe_td).
  destruct (sail_clear_written_event_index_runs_safe reject_effects s_ret) as (tcl & Hcl & Hsafe_tcl).
  set (s_clear := SailPostlude.sail_postlude_dispatch_state s_ret).
  assert (Hno_clear : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_clear = None).
  { unfold s_clear, SailPostlude.sail_postlude_dispatch_state.
    now rewrite SailPostlude.sail_clear_written_event_index_preserves_trigger. }
  destruct (sail_update_triggers_disabled_safe reject_effects s_clear Hno_clear)
    as (tu & Hu & Hsafe_tu).
  eexists. split.
  - unfold Sail.try_step, Sail.ext_pre_step_hook; cbn beta iota zeta.
    eapply sail_run_bind.
    { eapply sail_run_bind; [exact Hirq | exact (TryStepSuccess.lift_register_fragment fallback b_irq _ _ _ _ _ _ Hp)]. }
    eapply sail_run_bind; [exact (TryStepSuccess.lift_register_fragment fallback b_irq _ _ _ _ _ _ Hg) |].
    eapply sail_run_bind.
    { eapply sail_run_bind; [|exact (TryStepSuccess.lift_register_fragment fallback b_irq _ _ _ _ _ _ Hh)].
      econstructor; [reflexivity | constructor]. }
    rewrite Hinitial_sample.
    eapply sail_run_bind; [exact Hbody |].
    cbn beta iota zeta.
    eapply sail_run_bind.
    { eapply sail_run_bind; [exact (TryStepSuccess.lift_register_fragment fallback b_body _ _ _ _ _ _ Hcheck) |
                            exact (TryStepSuccess.lift_register_fragment fallback b_body _ _ _ _ _ _ Hh')]. }
    rewrite Hafter.
    eapply sail_run_bind; [exact (TryStepSuccess.lift_register_fragment fallback b_body _ _ _ _ _ _ Hpc) |].
    fold s_pc.
    (* The active tail checks retirement, clears event bookkeeping, and
       returns false (not waiting); it does not tick the clock here. *)
    unfold successful_try_step_state. fold s_pc s_ret s_clear.
    eapply sail_run_bind; [exact (TryStepSuccess.lift_register_fragment fallback b_body _ _ _ _ _ _ He) |].
    cbn beta iota zeta. cbn [Sail.get_config_rvfi].
    eapply sail_run_bind; [|constructor].
    eapply sail_run_bind; [|constructor].
    eapply sail_run_bind; [|exact (TryStepSuccess.lift_register_fragment fallback b_body _ _ _ _ _ _ Hu)].
    eapply sail_run_bind; [|exact (TryStepSuccess.lift_register_fragment fallback b_body _ _ _ _ _ _ Hcl)].
    eapply sail_run_bind; [exact (TryStepSuccess.lift_register_fragment fallback b_body _ _ _ _ _ _ Hret) |
                          exact (TryStepSuccess.lift_register_fragment fallback b_body _ _ _ _ _ _ Hdisp)].
  - repeat first [apply Forall_app; split | assumption | constructor].
Qed.

Theorem sail_scalar_try_step_success_slot16_safe_trace board step_no exit_wait
    s mem s_irq s_body body_mem info ti tb waiting final trace :
  sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt)
    (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run (sail_scalar_physical_effects board) (Sail.run_hart_active step_no)
    (sample_retirement_state s_irq, mem)
    (ST.Step_Execute (ST.Retire_Success tt, info)) (s_body, body_mem) tb ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None ->
  Forall scalar_pmp_slot16_event_safe ti ->
  Forall scalar_pmp_slot16_event_safe tb ->
  sail_run (sail_scalar_physical_effects board) (Sail.try_step step_no exit_wait)
    (s, mem) waiting final trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hirq Hactive Hbody Hafter Hno_trigger Hsafe_irq Hsafe_body Hrun.
  apply ScalarAccessRetiredMacro.scalar_run_register_handler in Hirq, Hbody.
  destruct (sail_try_step_success_from_hart_state_slot16_safe (sail_scalar_physical_effects board)
    step_no exit_wait s mem s_irq mem s_body body_mem (ST.HART_ACTIVE tt) info ti tb
    Hirq Hactive Hbody Hafter Hno_trigger Hsafe_irq Hsafe_body)
    as (expected & Hexpected & Hsafe).
  apply (proj2 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _)) in Hexpected.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hexpected) as (_ & _ & ->).
  exact Hsafe.
Qed.
