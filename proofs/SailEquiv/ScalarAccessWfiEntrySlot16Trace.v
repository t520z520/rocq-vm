(** * Slot 16 event safety for actual WFI entry and clocking *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailMacro
  MacroSchedule ClockBridge TryStepIllegal IrqEquivTimerProfile WfiEquiv
  SailScalarPhysicalBus ScalarAccessRetiredMacro ScalarAccessPmaRangeComposition
  ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessClockSlot16Trace
  ScalarAccessTryStepSlot16Trace ScalarAccessUpdateMipSlot16Trace ScalarAccessUpdateMipRegisterFrame.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.

Theorem sail_try_step_enter_wfi_slot16_safe {B}
    (fallback : effect_handler_on (ST.regstate * B)) step_no exit_wait
    s b s_irq b_irq s_body b_body info ti tb :
  sail_run (with_registers_and_bus fallback) (Sail.update_mip tt)
    (s,b) tt (s_irq,b_irq) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run (with_registers_and_bus fallback) (Sail.run_hart_active step_no)
    (sample_retirement_state s_irq,b_irq)
    (ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI, info)) (s_body,b_body) tb ->
  Forall scalar_pmp_slot16_event_safe ti ->
  Forall scalar_pmp_slot16_event_safe tb ->
  exists tr, sail_run (with_registers_and_bus fallback) (Sail.try_step step_no exit_wait)
    (s,b) true (sail_wfi_wait_state s_body info,b_body) tr /\
    Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros Hirq Hinitial Hbody Hsafe_irq Hsafe_body.
  destruct (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe reject_effects s_irq sail_priv_reg) as (tp & Hp & Hsafe_tp).
  destruct (ScalarAccessTryStepSlot16Trace.sail_retire_gate_runs_safe reject_effects s_irq (ST.register_lookup sail_priv_reg s_irq))
    as (tg & Hg & Hsafe_tg).
  set (s_sample := sample_retirement_state s_irq) in *.
  assert (Hinitial_sample : ST.register_lookup SailPostlude.sail_hart_state_reg s_sample = ST.HART_ACTIVE tt).
  { unfold s_sample. now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe reject_effects s_sample SailPostlude.sail_hart_state_reg)
    as (trhs & Hhs & Hsafe_trhs).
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
    cbn beta iota zeta.
    cbn [Sail.wait_is_nop Sail.get_config_print_instr].
    unfold sail_wfi_wait_state.
    eapply run_sail_sound with (fuel := 8%nat).
    cbn [run_sail with_registers_and_bus ST.Defs.bind ST.Defs.bind0
         ST.Interface.iMon_bind ST.Defs.returnm ST.returnM
         ST.Defs.read_reg ST.Defs.write_reg
         Sail.get_config_print_instr Sail.wait_is_nop].
    rewrite register_lookup_set_same.
    cbn beta iota zeta. reflexivity.
  - repeat first [apply Forall_app; split | assumption | constructor].
Qed.

Theorem sail_scalar_certify_wfi_entry_round_slot16_from_phases
    ram_size i s mem s_irq s_body body_mem info ti tb :
  let board := sail_rva20s64_board_config ram_size in
  let effects := sail_scalar_physical_effects board in
  input_tick i = (fun _ => true) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  sail_run effects (Sail.run_hart_active (input_step_no i)) (sample_retirement_state s_irq, mem)
    (ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI, info)) (s_body, body_mem) tb ->
  Forall scalar_pmp_slot16_event_safe tb ->
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  intros board effects Htick HS Hactive Hupdate Hbody Hsafe_body.
  pose proof (sail_scalar_update_mip_slot16_safe_trace board s mem tt (s_irq, mem) ti HS Hupdate) as Hsafe_update.
  assert (Hactive_irq : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt).
  { rewrite <- (sample_retirement_lookup_other SailPostlude.sail_hart_state_reg s_irq eq_refl).
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      SailPostlude.sail_hart_state_reg HS eq_refl eq_refl Hupdate).
    exact Hactive. }
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hupdate)
    as Hupdate_register.
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hbody)
    as Hbody_register.
  destruct (sail_try_step_enter_wfi_slot16_safe effects (input_step_no i) (input_exit_wait i)
    s mem s_irq mem s_body body_mem info ti tb Hupdate_register Hactive_irq Hbody_register
    Hsafe_update Hsafe_body) as (expected & Hexpected & Hsafe).
  apply (proj2 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _)) in Hexpected.
  intros waiting final final_mem trace Hrun. rewrite Htick in Hrun.
  destruct (ScalarAccessClockSlot16Trace.scalar_pmp_slot16_clock_run reject_effects
    (sail_wfi_wait_state s_body info)) as (t_clock & Hclock & _).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board body_mem _ _ _ _ _ _ Hclock) as Hclock_physical.
  assert (Hcanonical : sail_macro_step effects (input_step_no i) (input_exit_wait i) (fun _ => true)
    s mem true (tick_clock_state (sail_wfi_wait_state s_body info)) body_mem (expected ++ (t_clock ++ []))).
  { unfold sail_macro_step, sail_macro_program.
    eapply sail_run_bind; [exact Hexpected|].
    cbn beta. eapply sail_run_bind; [exact Hclock_physical|constructor]. }
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hcanonical)
    as (-> & _ & _ & _).
  eapply sail_scalar_macro_append_clock_slot16_safe; eassumption.
Qed.
