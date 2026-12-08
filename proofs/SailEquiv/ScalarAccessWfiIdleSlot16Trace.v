(** * Slot 16 event safety for an actual WFI idle round *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro MacroSchedule ClockBridge TryStepIllegal SailScalarPhysicalBus ScalarAccessRetiredMacro SailIrqUpdate IrqEquivUpdateFull IrqEquivTimerProfile WfiEquivWake
  ScalarAccessPmaRangeComposition ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessReadMipSlot16Trace ScalarAccessUpdateMipSlot16Trace ScalarAccessUpdateMipRegisterFrame
  ScalarAccessTryStepSlot16Trace ScalarAccessClockSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.

Local Notation slot16_run := ScalarAccessUpdateMipSlot16Trace.slot16_run.
Local Notation slot16_bind := ScalarAccessUpdateMipSlot16Trace.slot16_bind.
Local Notation slot16_return := ScalarAccessUpdateMipSlot16Trace.slot16_return.
Local Notation slot16_read := ScalarAccessUpdateMipSlot16Trace.slot16_read.

Local Lemma scalar_wfi_idle_wake_expected s :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  exists wake, slot16_run reject_effects (Sail.shouldWakeForInterrupt tt) s wake s.
Proof.
  intro HS. unfold Sail.shouldWakeForInterrupt.
  exists (neq_vec (and_vec (sail_mip_with_signals s)
    (ST.register_lookup sail_mie_reg_wake s)) sail_zero64).
  eapply slot16_bind with (v := sail_mip_with_signals s) (s1 := s).
  - now apply sail_read_mip_with_signals_slot16_safe_run.
  - cbn beta.
    eapply slot16_bind with (v := ST.register_lookup sail_mie_reg_wake s) (s1 := s).
    + apply slot16_read.
    + cbn beta. rewrite zeros64_eq. apply slot16_return.
Qed.

Local Lemma sail_scalar_wfi_idle_waiting_slot16_safe_run board s mem step_no info tw :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run (sail_scalar_physical_effects board) (Sail.shouldWakeForInterrupt tt)
    (s, mem) false (s, mem) tw ->
  slot16_run reject_effects (Sail.run_hart_waiting step_no ST.WAIT_WFI info false)
    s (ST.Step_Waiting ST.WAIT_WFI) s.
Proof.
  intros HS Hwake.
  destruct (scalar_wfi_idle_wake_expected s HS) as (wake & t & Hlocal & Hsafe).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hlocal) as Hphysical.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hphysical Hwake) as (-> & _ & _).
  eapply slot16_bind.
  - exists t. exact (conj Hlocal Hsafe).
  - cbn beta iota. cbn [Sail.get_config_print_instr].
    eexists. split.
    + eapply run_sail_sound with (fuel := 4%nat).
      cbn [run_sail with_registers ST.Defs.bind ST.Defs.bind0 ST.Interface.iMon_bind
        ST.Defs.returnm ST.returnM ST.Defs.read_reg ST.Defs.write_reg
        Sail.get_config_print_instr]. reflexivity.
    + repeat constructor.
Qed.

Theorem sail_scalar_certify_wfi_idle_round_slot16_from_phases
    ram_size i s mem s_irq info ti tw :
  let board := sail_rva20s64_board_config ram_size in
  let effects := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state s_irq in
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_WAITING (ST.WAIT_WFI, info) ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  sail_run effects (Sail.shouldWakeForInterrupt tt) (sampled, mem) false (sampled, mem) tw ->
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  intros board effects sampled Hexit Htick HS Hwaiting Hupdate Hwake.
  pose proof (sail_scalar_update_mip_slot16_safe_trace board s mem tt (s_irq, mem) ti HS Hupdate) as Hsafe_update.
  assert (Hwaiting_sampled : ST.register_lookup SailPostlude.sail_hart_state_reg sampled =
    ST.HART_WAITING (ST.WAIT_WFI, info)).
  { unfold sampled.
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      SailPostlude.sail_hart_state_reg HS eq_refl eq_refl Hupdate).
    exact Hwaiting. }
  pose proof (sail_scalar_sample_after_update_mip_preserves_misa board s mem s_irq ti HS Hupdate) as HS_sampled.
  destruct (sail_scalar_wfi_idle_waiting_slot16_safe_run board sampled mem (input_step_no i) info tw HS_sampled Hwake)
    as (t_idle & Hidle & Hsafe_idle).
  destruct (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe reject_effects s_irq sail_priv_reg)
    as (t_priv & Hpriv & Hsafe_priv).
  destruct (ScalarAccessTryStepSlot16Trace.sail_retire_gate_runs_safe reject_effects s_irq
    (ST.register_lookup sail_priv_reg s_irq)) as (t_gate & Hgate & Hsafe_gate).
  destruct (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe reject_effects sampled
    SailPostlude.sail_hart_state_reg) as (t_status & Hstatus & Hsafe_status).
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hupdate)
    as Hupdate_register.
  assert (Hexact : exists trace,
    sail_run (with_registers_and_bus effects) (Sail.try_step (input_step_no i) false) (s, mem) true (sampled, mem) trace /\
    Forall scalar_pmp_slot16_event_safe trace).
  { eexists. split; [|shelve].
    unfold Sail.try_step, Sail.ext_pre_step_hook; cbn beta iota zeta.
    eapply sail_run_bind; [eapply sail_run_bind; [exact Hupdate_register | exact (TryStepIllegal.lift_register_fragment effects mem _ _ _ _ _ _ Hpriv)]|].
    eapply sail_run_bind; [exact (TryStepIllegal.lift_register_fragment effects mem _ _ _ _ _ _ Hgate)|].
    eapply sail_run_bind.
    { eapply sail_run_bind; [|exact (TryStepIllegal.lift_register_fragment effects mem _ _ _ _ _ _ Hstatus)].
      econstructor; [reflexivity|constructor]. }
    rewrite Hwaiting_sampled.
    eapply sail_run_bind; [exact (TryStepIllegal.lift_register_fragment effects mem _ _ _ _ _ _ Hidle)|]. cbn beta iota zeta.
    eapply run_sail_sound with (fuel := 5%nat).
    cbn [run_sail with_registers_and_bus
      ST.Defs.bind ST.Defs.bind0 ST.Interface.iMon_bind ST.Defs.returnm ST.returnM ST.Defs.read_reg].
    unfold SailPostlude.sail_hart_state_reg in Hwaiting_sampled.
    rewrite Hwaiting_sampled.
    cbn [run_sail Sail.hart_is_waiting ST.Defs.assert_exp ST.Defs.returnm
      ST.Interface.iMon_bind ST.Defs.read_reg with_registers_and_bus].
    rewrite Hwaiting_sampled. reflexivity.
    Unshelve.
    repeat first [assumption | apply Forall_app; split | constructor]. }
  destruct Hexact as (expected & Hexpected & Hsafe).
  apply (proj2 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _)) in Hexpected.
  intros waiting final final_mem trace Hrun. rewrite Hexit, Htick in Hrun.
  destruct (ScalarAccessClockSlot16Trace.scalar_pmp_slot16_clock_run reject_effects sampled) as (t_clock & Hclock & _).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hclock) as Hclock_physical.
  assert (Hcanonical : sail_macro_step effects (input_step_no i) false (fun _ => true)
    s mem true (tick_clock_state sampled) mem (expected ++ (t_clock ++ []))).
  { unfold sail_macro_step, sail_macro_program.
    eapply sail_run_bind; [exact Hexpected|].
    cbn beta. eapply sail_run_bind; [exact Hclock_physical|constructor]. }
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hcanonical)
    as (-> & _ & _ & _).
  eapply sail_scalar_macro_append_clock_slot16_safe; eassumption.
Qed.
