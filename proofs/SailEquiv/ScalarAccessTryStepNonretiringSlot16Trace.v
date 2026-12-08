(** * Slot 16 event safety for the nonretiring try_step shell *)
From Stdlib Require Import List.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  PCBridge ClockBridge TryStepIllegal IrqEquivTrapBoundary ScalarAccessPmpSlot16Trace
  SailScalarPhysicalBus ScalarAccessRetiredMacro ScalarAccessClockSlot16Trace
  ScalarAccessTryStepSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude.

Theorem sail_try_step_nonretiring_from_handler_slot16_safe {B}
    (fallback : effect_handler_on (ST.regstate * B)) step_no exit_wait
    s b s_irq b_irq s_body b_body s_trap b_trap initial step handler ti tb th :
  sail_run (with_registers_and_bus fallback) (Sail.update_mip tt)
    (s, b) tt (s_irq, b_irq) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = initial ->
  sail_nonretiring_handler step handler ->
  sail_run (with_registers_and_bus fallback) (match initial with
     | ST.HART_ACTIVE tt => Sail.run_hart_active step_no
     | ST.HART_WAITING (reason, wait_info) =>
         Sail.run_hart_waiting step_no reason wait_info exit_wait
     end)
    (sample_retirement_state s_irq, b_irq)
    step (s_body, b_body) tb ->
  sail_run (with_registers_and_bus fallback) handler
    (s_body, b_body) tt (s_trap, b_trap) th ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_trap = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_trap = None ->
  Forall scalar_pmp_slot16_event_safe ti ->
  Forall scalar_pmp_slot16_event_safe tb ->
  Forall scalar_pmp_slot16_event_safe th ->
  exists tr, sail_run (with_registers_and_bus fallback) (Sail.try_step step_no exit_wait)
    (s, b) false (interrupt_try_step_state s_trap, b_trap) tr /\
    Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros Hirq Hinitial Hkind Hbody Hhandler Hafter Hno_trigger Hsafe_irq Hsafe_body Hsafe_handler.
  set (s_pc := put_sail_pc s_trap (sail_nextpc s_trap)).
  set (s_clear := interrupt_try_step_state s_trap).
  assert (Hno_clear : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_clear = None).
  { unfold s_clear, interrupt_try_step_state, put_sail_pc.
    rewrite SailPostlude.sail_clear_written_event_index_preserves_trigger.
    now rewrite register_lookup_set_other by reflexivity. }
  destruct (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe reject_effects s_irq sail_priv_reg) as (tp & Hp & Hsafe_tp).
  destruct (ScalarAccessTryStepSlot16Trace.sail_retire_gate_runs_safe reject_effects s_irq (ST.register_lookup sail_priv_reg s_irq))
    as (tg & Hg & Hsafe_tg).
  set (s_sample := sample_retirement_state s_irq) in *.
  assert (Hinitial_sample : ST.register_lookup SailPostlude.sail_hart_state_reg s_sample = initial).
  { unfold s_sample. now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe reject_effects s_sample SailPostlude.sail_hart_state_reg)
    as (trhs & Hhs & Hsafe_trhs).
  destruct (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe reject_effects s_trap SailPostlude.sail_hart_state_reg)
    as (trha & Hha & Hsafe_trha).
  destruct (ScalarAccessTryStepSlot16Trace.sail_tick_pc_runs_safe reject_effects s_trap) as (tpc & Hpc & Hsafe_tpc).
  destruct (ScalarAccessTryStepSlot16Trace.sail_retire_counter_enabled_exact_safe reject_effects false s_pc) as (te & He & Hsafe_te).
  destruct (ScalarAccessTryStepSlot16Trace.sail_dispatch_events_runs_safe reject_effects s_pc) as (td & Hdisp & Hsafe_td).
  destruct (ScalarAccessTryStepSlot16Trace.sail_clear_written_event_index_runs_safe reject_effects s_pc) as (tc & Hclear & Hsafe_tc).
  destruct (ScalarAccessTryStepSlot16Trace.sail_update_triggers_disabled_safe reject_effects s_clear Hno_clear)
    as (tu & Hu & Hsafe_tu).
  eexists. split.
  - unfold Sail.try_step, Sail.ext_pre_step_hook; cbn beta iota zeta.
    eapply sail_run_bind.
    { eapply sail_run_bind; [exact Hirq | exact (TryStepIllegal.lift_register_fragment fallback b_irq _ _ _ _ _ _ Hp)]. }
    eapply sail_run_bind; [exact (TryStepIllegal.lift_register_fragment fallback b_irq _ _ _ _ _ _ Hg) |].
    eapply sail_run_bind.
    { eapply sail_run_bind; [|exact (TryStepIllegal.lift_register_fragment fallback b_irq _ _ _ _ _ _ Hhs)].
      econstructor; [reflexivity | constructor]. }
    rewrite Hinitial_sample.
    eapply sail_run_bind; [exact Hbody |].
    destruct Hkind; cbn beta iota zeta.
    all: eapply sail_run_bind;
      [eapply sail_run_bind; [exact Hhandler |
          exact (TryStepIllegal.lift_register_fragment fallback b_trap _ _ _ _ _ _ Hha)] |].
    all: rewrite Hafter.
    all: eapply sail_run_bind; [exact (TryStepIllegal.lift_register_fragment fallback b_trap _ _ _ _ _ _ Hpc) |].
    all: eapply sail_run_bind; [exact (TryStepIllegal.lift_register_fragment fallback b_trap _ _ _ _ _ _ He) |].
    all: cbn beta iota zeta. cbn [Sail.get_config_rvfi].
    all: eapply sail_run_bind; [|constructor].
    all: eapply sail_run_bind; [|constructor].
    all: eapply sail_run_bind; [|exact (TryStepIllegal.lift_register_fragment fallback b_trap _ _ _ _ _ _ Hu)].
    all: eapply sail_run_bind; [|exact (TryStepIllegal.lift_register_fragment fallback b_trap _ _ _ _ _ _ Hclear)].
    all: eapply sail_run_bind; [constructor | exact (TryStepIllegal.lift_register_fragment fallback b_trap _ _ _ _ _ _ Hdisp)].
  - repeat first [apply Forall_app; split | assumption | constructor].
Qed.

Theorem sail_scalar_macro_nonretiring_from_handler_slot16_safe_trace board step_no exit_wait
    s mem s_irq s_body body_mem s_trap trap_mem step handler ti tb th final final_mem trace :
  let effects := sail_scalar_physical_effects board in
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_nonretiring_handler step handler ->
  sail_run effects (Sail.run_hart_active step_no)
    (sample_retirement_state s_irq, mem) step (s_body, body_mem) tb ->
  sail_run effects handler (s_body, body_mem) tt (s_trap, trap_mem) th ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_trap = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_trap = None ->
  Forall scalar_pmp_slot16_event_safe ti ->
  Forall scalar_pmp_slot16_event_safe tb ->
  Forall scalar_pmp_slot16_event_safe th ->
  sail_macro_step effects step_no exit_wait (fun _ => true) s mem false final final_mem trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros effects Hirq Hactive Hkind Hbody Hhandler Hafter Hno_trigger
    Hsafe_irq Hsafe_body Hsafe_handler Hrun.
  apply ScalarAccessRetiredMacro.scalar_run_register_handler in Hirq, Hbody, Hhandler.
  destruct (sail_try_step_nonretiring_from_handler_slot16_safe effects step_no exit_wait
    s mem s_irq mem s_body body_mem s_trap trap_mem (ST.HART_ACTIVE tt) step handler ti tb th
    Hirq Hactive Hkind Hbody Hhandler Hafter Hno_trigger Hsafe_irq Hsafe_body Hsafe_handler)
    as (try_trace & Htry & Hsafe_try).
  apply (proj2 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _)) in Htry.
  eapply sail_scalar_macro_append_clock_slot16_safe; [exact Htry|exact Hsafe_try|exact Hrun].
Qed.
