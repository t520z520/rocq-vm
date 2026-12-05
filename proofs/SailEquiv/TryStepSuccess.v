From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro XRegBridge PCBridge ClockBridge.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Definition successful_try_step_state s :=
  let committed := put_sail_pc s (sail_nextpc s) in
  SailPostlude.sail_postlude_dispatch_state (retire_counter_state true committed).

Lemma successful_try_step_clock_mtime s :
  ST.register_lookup sail_mtime_reg (tick_clock_state (successful_try_step_state s)) =
  bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  rewrite tick_clock_mtime. unfold successful_try_step_state, put_sail_pc.
  now rewrite SailPostlude.sail_postlude_dispatch_lookup_other,
    retire_counter_lookup_other, register_lookup_set_other by reflexivity.
Qed.

Local Lemma lift_register_fragment {B} (fallback : effect_handler_on (ST.regstate * B))
    b A (m : ST.M A) s v s' tr :
  sail_run (with_registers reject_effects) m s v s' tr ->
  sail_run (with_registers_and_bus fallback) m (s, b) v (s', b) tr.
Proof.
  apply (sail_run_embed _ _ (fun sr => (sr, b))).
  intros U oc p a p' H. destruct oc; cbn [with_registers reject_effects] in H;
    try discriminate; inversion H; reflexivity.
Qed.

(* The generated active instruction path and the waiting path share the
   retirement postlude whenever their body returns Retire_Success. *)
Theorem sail_try_step_success_from_hart_state {B} (fallback : effect_handler_on (ST.regstate * B))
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
  exists tr, sail_run (with_registers_and_bus fallback) (Sail.try_step step_no exit_wait)
    (s, b) false (successful_try_step_state s_body, b_body) tr.
Proof.
  intros Hirq Hinitial Hbody Hafter Hno_trigger.
  set (s_pc := put_sail_pc s_body (sail_nextpc s_body)).
  set (s_ret := retire_counter_state true s_pc).
  assert (Hno_ret : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_ret = None).
  { unfold s_ret, s_pc, put_sail_pc.
    now rewrite retire_counter_lookup_other, register_lookup_set_other by reflexivity. }
  destruct (SailPostlude.sail_read_reg_runs reject_effects s_irq sail_priv_reg) as [tp Hp].
  destruct (sail_retire_gate_runs reject_effects s_irq (ST.register_lookup sail_priv_reg s_irq)) as [tg Hg].
  set (s_sample := sample_retirement_state s_irq) in *.
  assert (Hinitial_sample : ST.register_lookup SailPostlude.sail_hart_state_reg s_sample = initial).
  { unfold s_sample. now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (SailPostlude.sail_read_reg_runs reject_effects s_sample SailPostlude.sail_hart_state_reg)
    as [th Hh].
  destruct (SailPostlude.sail_check_active_retirement_exact reject_effects s_body
    (ST.instr_info_fetch_privilege info) (ST.instr_info_fetch_trigger_reentrance info) Hafter)
    as [tc Hcheck].
  destruct (SailPostlude.sail_read_reg_runs reject_effects s_body SailPostlude.sail_hart_state_reg)
    as [th' Hh'].
  destruct (sail_tick_pc_runs reject_effects s_body) as [tpc Hpc].
  destruct (sail_retire_counter_enabled_exact reject_effects true s_pc) as [te He].
  destruct (sail_retire_counter_write_exact reject_effects true s_pc) as [trr Hret].
  destruct (SailPostlude.sail_dispatch_events_runs reject_effects s_ret) as [td Hdisp].
  destruct (SailPostlude.sail_clear_written_event_index_runs reject_effects s_ret) as [tcl Hcl].
  set (s_clear := SailPostlude.sail_postlude_dispatch_state s_ret).
  assert (Hno_clear : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_clear = None).
  { unfold s_clear, SailPostlude.sail_postlude_dispatch_state.
    now rewrite SailPostlude.sail_clear_written_event_index_preserves_trigger. }
  destruct (SailPostlude.sail_update_triggers_disabled_runs reject_effects s_clear Hno_clear)
    as [tu Hu].
  eexists. unfold Sail.try_step, Sail.ext_pre_step_hook; cbn beta iota zeta.
  eapply sail_run_bind.
  { eapply sail_run_bind; [exact Hirq | exact (lift_register_fragment fallback b_irq _ _ _ _ _ _ Hp)]. }
  eapply sail_run_bind; [exact (lift_register_fragment fallback b_irq _ _ _ _ _ _ Hg) |].
  eapply sail_run_bind.
  { eapply sail_run_bind; [|exact (lift_register_fragment fallback b_irq _ _ _ _ _ _ Hh)].
    econstructor; [reflexivity | constructor]. }
  rewrite Hinitial_sample.
  eapply sail_run_bind; [exact Hbody |].
  cbn beta iota zeta.
  eapply sail_run_bind.
  { eapply sail_run_bind; [exact (lift_register_fragment fallback b_body _ _ _ _ _ _ Hcheck) |
                          exact (lift_register_fragment fallback b_body _ _ _ _ _ _ Hh')]. }
  rewrite Hafter.
  eapply sail_run_bind; [exact (lift_register_fragment fallback b_body _ _ _ _ _ _ Hpc) |].
  fold s_pc.
  (* The active tail checks retirement, clears event bookkeeping, and
     returns false (not waiting); it does not tick the clock here. *)
  unfold successful_try_step_state. fold s_pc s_ret s_clear.
  eapply sail_run_bind; [exact (lift_register_fragment fallback b_body _ _ _ _ _ _ He) |].
  cbn beta iota zeta. cbn [Sail.get_config_rvfi].
  eapply sail_run_bind; [|constructor].
  eapply sail_run_bind; [|constructor].
  eapply sail_run_bind; [|exact (lift_register_fragment fallback b_body _ _ _ _ _ _ Hu)].
  eapply sail_run_bind; [|exact (lift_register_fragment fallback b_body _ _ _ _ _ _ Hcl)].
  eapply sail_run_bind; [exact (lift_register_fragment fallback b_body _ _ _ _ _ _ Hret) |
                        exact (lift_register_fragment fallback b_body _ _ _ _ _ _ Hdisp)].
Qed.

Theorem sail_try_step_success_from_active {B} (fallback : effect_handler_on (ST.regstate * B))
    step_no exit_wait s b s_irq b_irq s_body b_body info ti tb :
  sail_run (with_registers_and_bus fallback) (Sail.update_mip tt) (s, b) tt (s_irq, b_irq) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run (with_registers_and_bus fallback) (Sail.run_hart_active step_no)
    (sample_retirement_state s_irq, b_irq)
    (ST.Step_Execute (ST.Retire_Success tt, info)) (s_body, b_body) tb ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None ->
  exists tr, sail_run (with_registers_and_bus fallback) (Sail.try_step step_no exit_wait)
    (s, b) false (successful_try_step_state s_body, b_body) tr.
Proof. intros. eapply sail_try_step_success_from_hart_state; eassumption. Qed.

Theorem sail_try_step_success_from_wfi {B} (fallback : effect_handler_on (ST.regstate * B))
    step_no exit_wait s b s_irq b_irq s_body b_body info ti tb :
  sail_run (with_registers_and_bus fallback) (Sail.update_mip tt) (s, b) tt (s_irq, b_irq) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_WAITING (ST.WAIT_WFI, info) ->
  sail_run (with_registers_and_bus fallback) (Sail.run_hart_waiting step_no ST.WAIT_WFI info exit_wait)
    (sample_retirement_state s_irq, b_irq)
    (ST.Step_Execute (ST.Retire_Success tt, info)) (s_body, b_body) tb ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None ->
  exists tr, sail_run (with_registers_and_bus fallback) (Sail.try_step step_no exit_wait)
    (s, b) false (successful_try_step_state s_body, b_body) tr.
Proof. intros. eapply sail_try_step_success_from_hart_state; eassumption. Qed.

Corollary sail_macro_success_from_active {B} (fallback : effect_handler_on (ST.regstate * B))
    step_no exit_wait s b s_irq b_irq s_body b_body info ti tb :
  sail_run (with_registers_and_bus fallback) (Sail.update_mip tt) (s, b) tt (s_irq, b_irq) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run (with_registers_and_bus fallback) (Sail.run_hart_active step_no)
    (sample_retirement_state s_irq, b_irq)
    (ST.Step_Execute (ST.Retire_Success tt, info)) (s_body, b_body) tb ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None ->
  exists tr, sail_macro_step (with_registers_and_bus fallback) step_no exit_wait (fun _ => true)
    s b false (tick_clock_state (successful_try_step_state s_body)) b_body tr.
Proof.
  intros Hirq Hactive Hbody Hafter Hno_trigger.
  destruct (sail_try_step_success_from_active fallback step_no exit_wait
    s b s_irq b_irq s_body b_body info ti tb Hirq Hactive Hbody Hafter Hno_trigger) as [tr Hstep].
  destruct (sail_tick_clock_exact reject_effects (successful_try_step_state s_body)) as [tc Hclock].
  exists (tr ++ (tc ++ nil))%list. unfold sail_macro_step, sail_macro_program.
  eapply sail_run_bind; [exact Hstep |].
  cbn beta iota. eapply sail_run_bind.
  - exact (lift_register_fragment fallback b_body _ _ _ _ _ _ Hclock).
  - constructor.
Qed.

Corollary sail_macro_success_from_wfi {B} (fallback : effect_handler_on (ST.regstate * B))
    step_no exit_wait s b s_irq b_irq s_body b_body info ti tb :
  sail_run (with_registers_and_bus fallback) (Sail.update_mip tt) (s, b) tt (s_irq, b_irq) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_WAITING (ST.WAIT_WFI, info) ->
  sail_run (with_registers_and_bus fallback) (Sail.run_hart_waiting step_no ST.WAIT_WFI info exit_wait)
    (sample_retirement_state s_irq, b_irq)
    (ST.Step_Execute (ST.Retire_Success tt, info)) (s_body, b_body) tb ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None ->
  exists tr, sail_macro_step (with_registers_and_bus fallback) step_no exit_wait (fun _ => true)
    s b false (tick_clock_state (successful_try_step_state s_body)) b_body tr.
Proof.
  intros Hirq Hactive Hbody Hafter Hno_trigger.
  destruct (sail_try_step_success_from_wfi fallback step_no exit_wait
    s b s_irq b_irq s_body b_body info ti tb Hirq Hactive Hbody Hafter Hno_trigger) as [tr Hstep].
  destruct (sail_tick_clock_exact reject_effects (successful_try_step_state s_body)) as [tc Hclock].
  exists (tr ++ (tc ++ nil))%list. unfold sail_macro_step, sail_macro_program.
  eapply sail_run_bind; [exact Hstep |].
  cbn beta iota. eapply sail_run_bind.
  - exact (lift_register_fragment fallback b_body _ _ _ _ _ _ Hclock).
  - constructor.
Qed.

(* Close a successful instruction boundary from related body outputs. The
   remaining obligation for an instruction family is its run_hart_active
   proof (including real fetch), and relating IRQ materialization inputs. *)
Theorem sail_macro_retired_boundary_from_active {B} (fallback : effect_handler_on (ST.regstate * B))
    step_no exit_wait s b s_irq s_body info ti tb cs inc_cy inc_ir h' :
  sail_run (with_registers_and_bus fallback) (Sail.update_mip tt) (s, b) tt (s_irq, b) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run (with_registers_and_bus fallback) (Sail.run_hart_active step_no)
    (sample_retirement_state s_irq, b)
    (ST.Step_Execute (ST.Retire_Success tt, info)) (s_body, b) tb ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None ->
  sail_nextpc s_body = hart_pc h' ->
  R_xregs h' s_body ->
  R_counters cs s_body ->
  clock_gate s_body (ST.register_lookup sail_priv_reg s_body) = inc_cy ->
  ST.register_lookup sail_minstret_increment_reg s_body = inc_ir ->
  hart_csr h' = bump_counters_with inc_cy inc_ir cs ->
  exists s' tr,
    sail_macro_step (with_registers_and_bus fallback) step_no exit_wait (fun _ => true)
      s b false s' b tr /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' = bv_add_Z (ST.register_lookup sail_mtime_reg s_body) 1.
Proof.
  intros Hirq Hactive Hbody Hafter Hno_trigger Hnext Hx Hc Hcy Hir Hh.
  destruct (sail_macro_success_from_active fallback step_no exit_wait
    s b s_irq b s_body b info ti tb Hirq Hactive Hbody Hafter Hno_trigger) as [tr Hmacro].
  set (s_pc := put_sail_pc s_body (sail_nextpc s_body)).
  assert (Hc_pc : R_counters cs s_pc).
  { unfold R_counters, s_pc, put_sail_pc.
    now rewrite !register_lookup_set_other by reflexivity. }
  assert (Hcy_pc : clock_gate s_pc (ST.register_lookup sail_priv_reg s_pc) = inc_cy).
  { unfold clock_gate, s_pc, put_sail_pc.
    now rewrite !register_lookup_set_other by reflexivity. }
  assert (Hir_pc : (true && ST.register_lookup sail_minstret_increment_reg s_pc)%bool = inc_ir).
  { unfold s_pc, put_sail_pc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hno_pc : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_pc = None).
  { unfold s_pc, put_sail_pc. now rewrite register_lookup_set_other by reflexivity. }
  destruct (SailPostlude.sail_counter_dispatch_suffix_agrees reject_effects true inc_cy inc_ir
    cs s_pc Hc_pc Hcy_pc Hir_pc Hno_pc) as (ta & _ & Hcounter).
  exists (SailPostlude.account_dispatch_state true s_pc), tr.
  split; [exact Hmacro |]. split.
  - unfold R_pc. rewrite SailPostlude.account_dispatch_preserves_pc.
    unfold s_pc. now rewrite sail_pc_put_pc.
  - split.
    + intro r. rewrite SailPostlude.account_dispatch_preserves_xread. unfold s_pc.
      rewrite pc_write_preserves_xread. apply Hx.
    + split; [now rewrite Hh | apply successful_try_step_clock_mtime].
Qed.
