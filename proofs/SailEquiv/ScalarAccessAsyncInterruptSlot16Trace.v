(** * Slot 16 event safety for a selected pending interrupt's step and clock *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailMacro
  SailEarlyReturn MacroSchedule MachineRegisterEquiv IrqEquivActive PCBridge ClockBridge TryStepIllegal IrqEquivTimerProfile IrqEquivTrapBoundary
  SailScalarPhysicalBus ScalarAccessRetiredMacro ScalarAccessPmaRangeComposition
  ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessClockSlot16Trace
  ScalarAccessTryStepSlot16Trace ScalarAccessOrdinaryPendingSetSlot16Trace
  ScalarAccessUpdateMipSlot16Trace ScalarAccessUpdateMipRegisterFrame.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.

Theorem sail_try_step_interrupt_from_handler_slot16_safe {B}
    (fallback : effect_handler_on (ST.regstate * B)) step_no exit_wait
    s b s_irq b_irq s_body b_body s_trap b_trap intr priv ti tb th :
  sail_run (with_registers_and_bus fallback) (Sail.update_mip tt)
    (s, b) tt (s_irq, b_irq) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run (with_registers_and_bus fallback) (Sail.run_hart_active step_no)
    (sample_retirement_state s_irq, b_irq)
    (ST.Step_Pending_Interrupt (intr, priv)) (s_body, b_body) tb ->
  sail_run (with_registers_and_bus fallback) (Sail.handle_interrupt intr priv)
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
  intros Hirq Hinitial Hbody Hhandler Hafter Hno_trigger Hsafe_irq Hsafe_body Hsafe_handler.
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
  assert (Hinitial_sample : ST.register_lookup SailPostlude.sail_hart_state_reg s_sample = ST.HART_ACTIVE tt).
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
    cbn beta iota zeta. cbn [Sail.get_config_print_instr].
    eapply sail_run_bind.
    { eapply sail_run_bind; [|exact (TryStepIllegal.lift_register_fragment fallback b_trap _ _ _ _ _ _ Hha)].
      eapply sail_run_bind; [constructor|exact Hhandler]. }
    rewrite Hafter.
    eapply sail_run_bind; [exact (TryStepIllegal.lift_register_fragment fallback b_trap _ _ _ _ _ _ Hpc) |].
    eapply sail_run_bind; [exact (TryStepIllegal.lift_register_fragment fallback b_trap _ _ _ _ _ _ He) |].
    cbn beta iota zeta. cbn [Sail.get_config_rvfi].
    eapply sail_run_bind; [|constructor].
    eapply sail_run_bind; [|constructor].
    eapply sail_run_bind; [|exact (TryStepIllegal.lift_register_fragment fallback b_trap _ _ _ _ _ _ Hu)].
    eapply sail_run_bind; [|exact (TryStepIllegal.lift_register_fragment fallback b_trap _ _ _ _ _ _ Hclear)].
    eapply sail_run_bind; [constructor | exact (TryStepIllegal.lift_register_fragment fallback b_trap _ _ _ _ _ _ Hdisp)].
  - repeat first [apply Forall_app; split | assumption | constructor].
Qed.

Local Ltac scalar_irq_reject_extra :=
  intros T e st; destruct st as [registers memory]; reflexivity.

Local Ltac scalar_irq_active_reg :=
  eapply run_lift_then_catch; [scalar_irq_reject_extra |
    econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Theorem sail_scalar_pending_interrupt_active_slot16_safe_run board mem s step_no intr priv tr :
  sail_run (sail_scalar_physical_effects board)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) (Some (intr, priv)) (s, mem) tr ->
  Forall scalar_pmp_slot16_event_safe tr ->
  exists tr', sail_run (sail_scalar_physical_effects board)
    (Sail.run_hart_active step_no) (s, mem)
    (ST.Step_Pending_Interrupt (intr, priv)) (s, mem) tr' /\
    Forall scalar_pmp_slot16_event_safe tr'.
Proof.
  intros Hdisp Hsafe. unfold Sail.run_hart_active. eexists. split; [|shelve].
  scalar_irq_active_reg.
  rewrite pending_trigger_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  scalar_irq_active_reg.
  eapply run_lift_then_catch; [scalar_irq_reject_extra | exact Hdisp | cbn beta iota zeta].
  cbn [ST.Defs.bind0 ST.Defs.early_return ST.Defs.throw ST.Defs.catch_early_return
       ST.Defs.try_catch ST.Defs.bind ST.Interface.iMon_bind].
  constructor.
  Unshelve.
  repeat first [assumption | apply Forall_app; split | constructor].
Qed.

Theorem sail_scalar_certify_pending_interrupt_round_slot16_from_phases
    ram_size i s mem s_irq s_trap pm intr priv ti td th :
  let board := sail_rva20s64_board_config ram_size in
  let effects := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state s_irq in
  input_tick i = (fun _ => true) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  ST.register_lookup sail_priv_reg s = sail_privilege_of pm ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  sail_run effects (Sail.dispatchInterrupt (sail_privilege_of pm))
    (sampled, mem) (Some (intr, priv)) (sampled, mem) td ->
  sail_run effects (Sail.handle_interrupt intr priv) (sampled, mem) tt (s_trap, mem) th ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_trap = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_trap = None ->
  Forall scalar_pmp_slot16_event_safe th ->
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  intros board effects sampled Htick HS Hactive Hpriv Hupdate Hdispatch Hhandler Hafter Hno_trigger Hsafe_handler.
  pose proof (sail_scalar_update_mip_slot16_safe_trace board s mem tt (s_irq, mem) ti HS Hupdate) as Hsafe_update.
  assert (Hactive_irq : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt).
  { rewrite <- (sample_retirement_lookup_other SailPostlude.sail_hart_state_reg s_irq eq_refl).
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      SailPostlude.sail_hart_state_reg HS eq_refl eq_refl Hupdate).
    exact Hactive. }
  assert (Hpriv_sampled : ST.register_lookup sail_priv_reg sampled = sail_privilege_of pm).
  { unfold sampled.
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      sail_priv_reg HS eq_refl eq_refl Hupdate).
    exact Hpriv. }
  pose proof (sail_scalar_sample_after_update_mip_preserves_misa board s mem s_irq ti HS Hupdate) as HS_sampled.
  pose proof (sail_scalar_dispatch_ordinary_slot16_safe_trace board sampled mem pm _ _ _
    HS_sampled Hdispatch) as Hsafe_dispatch.
  rewrite <- Hpriv_sampled in Hdispatch.
  destruct (sail_scalar_pending_interrupt_active_slot16_safe_run board mem sampled (input_step_no i)
    intr priv td Hdispatch Hsafe_dispatch) as (tb & Hbody & Hsafe_body).
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hupdate)
    as Hupdate_register.
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hbody)
    as Hbody_register.
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hhandler)
    as Hhandler_register.
  destruct (sail_try_step_interrupt_from_handler_slot16_safe effects (input_step_no i) (input_exit_wait i)
    s mem s_irq mem sampled mem s_trap mem intr priv ti tb th Hupdate_register Hactive_irq
    Hbody_register Hhandler_register Hafter Hno_trigger Hsafe_update Hsafe_body Hsafe_handler)
    as (expected & Hexpected & Hsafe).
  apply (proj2 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _)) in Hexpected.
  intros waiting final final_mem trace Hrun. rewrite Htick in Hrun.
  destruct (ScalarAccessClockSlot16Trace.scalar_pmp_slot16_clock_run reject_effects
    (interrupt_try_step_state s_trap)) as (t_clock & Hclock & _).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hclock) as Hclock_physical.
  assert (Hcanonical : sail_macro_step effects (input_step_no i) (input_exit_wait i) (fun _ => true)
    s mem false (tick_clock_state (interrupt_try_step_state s_trap)) mem (expected ++ (t_clock ++ []))).
  { unfold sail_macro_step, sail_macro_program.
    eapply sail_run_bind; [exact Hexpected|].
    cbn beta. eapply sail_run_bind; [exact Hclock_physical|constructor]. }
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hcanonical)
    as (-> & _ & _ & _).
  eapply sail_scalar_macro_append_clock_slot16_safe; eassumption.
Qed.
