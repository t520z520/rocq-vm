(** * Slot 16 event safety for a WFI wake followed by retirement *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro MacroSchedule ClockBridge SailScalarPhysicalBus IrqEquivTimerProfile WfiEquivWake TryStepSuccess
  ScalarAccessPmaRangeComposition ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessUpdateMipSlot16Trace ScalarAccessUpdateMipRegisterFrame ScalarAccessRetiredMacro
  ScalarAccessTryStepSlot16Trace ScalarAccessClockSlot16Trace ScalarAccessWfiIdleSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.

Local Notation slot16_run := ScalarAccessUpdateMipSlot16Trace.slot16_run.
Local Notation slot16_bind := ScalarAccessUpdateMipSlot16Trace.slot16_bind.

Local Lemma scalar_wfi_waiting_wake_slot16_safe_run board s mem step_no info tw :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run (sail_scalar_physical_effects board) (Sail.shouldWakeForInterrupt tt)
    (s, mem) true (s, mem) tw ->
  slot16_run reject_effects (Sail.run_hart_waiting step_no ST.WAIT_WFI info false)
    s (ST.Step_Execute (ST.Retire_Success tt, info)) (sail_wake_active_state s).
Proof.
  intros HS Hwake.
  destruct (ScalarAccessWfiIdleSlot16Trace.scalar_wfi_idle_wake_expected s HS)
    as (wake & t & Hlocal & Hsafe).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hlocal) as Hphysical.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hphysical Hwake) as (-> & _ & _).
  eapply slot16_bind.
  - exists t. exact (conj Hlocal Hsafe).
  - cbn beta iota. cbn [Sail.get_config_print_instr].
    unfold sail_wake_active_state.
    eexists. split.
    + eapply run_sail_sound with (fuel := 4%nat).
      cbn [run_sail with_registers ST.Defs.bind ST.Defs.bind0 ST.Interface.iMon_bind
        ST.Defs.returnm ST.returnM ST.Defs.read_reg ST.Defs.write_reg
        Sail.get_config_print_instr]. reflexivity.
    + repeat constructor; discriminate.
Qed.

Theorem sail_scalar_certify_wfi_wake_round_slot16_from_phases
    ram_size i s mem s_irq info ti tw :
  let board := sail_rva20s64_board_config ram_size in
  let effects := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state s_irq in
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_WAITING (ST.WAIT_WFI, info) ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  sail_run effects (Sail.shouldWakeForInterrupt tt) (sampled, mem) true (sampled, mem) tw ->
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  intros board effects sampled Hexit Htick HS Hwaiting Htrigger Hupdate Hwake.
  pose proof (sail_scalar_update_mip_slot16_safe_trace board s mem tt (s_irq, mem) ti HS Hupdate) as Hsafe_update.
  assert (Hwaiting_irq : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq =
    ST.HART_WAITING (ST.WAIT_WFI, info)).
  { rewrite <- (sample_retirement_lookup_other SailPostlude.sail_hart_state_reg s_irq eq_refl).
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      SailPostlude.sail_hart_state_reg HS eq_refl eq_refl Hupdate).
    exact Hwaiting. }
  pose proof (sail_scalar_sample_after_update_mip_preserves_misa board s mem s_irq ti HS Hupdate) as HS_sampled.
  destruct (scalar_wfi_waiting_wake_slot16_safe_run board sampled mem (input_step_no i) info tw HS_sampled Hwake)
    as (t_wake & Hwake_body & Hsafe_body).
  set (body := sail_wake_active_state sampled) in *.
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt).
  { unfold body, sail_wake_active_state. apply register_lookup_set_same. }
  assert (Htrigger_body : ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None).
  { unfold body, sail_wake_active_state, sampled.
    rewrite register_lookup_set_other by reflexivity.
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      SailPostlude.sail_written_trigger_index_reg HS eq_refl eq_refl Hupdate).
    exact Htrigger. }
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hwake_body) as Hwake_physical.
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hupdate)
    as Hupdate_register.
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hwake_physical)
    as Hwake_register.
  destruct (sail_try_step_success_from_hart_state_slot16_safe effects (input_step_no i) false
    s mem s_irq mem body mem (ST.HART_WAITING (ST.WAIT_WFI, info)) info ti t_wake
    Hupdate_register Hwaiting_irq Hwake_register Hactive_body Htrigger_body Hsafe_update Hsafe_body)
    as (expected & Hexpected & Hsafe).
  apply (proj2 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _)) in Hexpected.
  intros waiting final final_mem trace Hrun. rewrite Hexit, Htick in Hrun.
  destruct (ScalarAccessClockSlot16Trace.scalar_pmp_slot16_clock_run reject_effects
    (successful_try_step_state body)) as (t_clock & Hclock & _).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hclock) as Hclock_physical.
  assert (Hcanonical : sail_macro_step effects (input_step_no i) false (fun _ => true)
    s mem false (tick_clock_state (successful_try_step_state body)) mem (expected ++ (t_clock ++ []))).
  { unfold sail_macro_step, sail_macro_program.
    eapply sail_run_bind; [exact Hexpected|].
    cbn beta. eapply sail_run_bind; [exact Hclock_physical|constructor]. }
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hcanonical)
    as (-> & _ & _ & _).
  eapply sail_scalar_macro_append_clock_slot16_safe; eassumption.
Qed.
