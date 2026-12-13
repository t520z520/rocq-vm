(** * Exact clocked Supervisor WFI timeout with a slot 16 certificate *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro MacroSchedule ClockBridge SailPhysicalBus SailScalarPhysicalBus
  IrqEquivTimerProfile SailIrqUpdate TrapEquivEntry TrapEquivSupervisor IrqEquivTrapBoundary
  WfiEquivWake TryStepIllegal ScalarAccessRetiredMacro ScalarAccessPmaRangeComposition
  ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessUpdateMipSlot16Trace ScalarAccessUpdateMipRegisterFrame
  ScalarAccessWfiIdleSlot16Trace ScalarAccessOrdinaryIllegalSlot16Trace
  ScalarAccessTryStepNonretiringSlot16Trace ScalarAccessClockSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude WfiEquiv.

Import ListNotations.
Open Scope Z_scope.

Local Notation slot16_run := ScalarAccessUpdateMipSlot16Trace.slot16_run.
Local Notation slot16_bind := ScalarAccessUpdateMipSlot16Trace.slot16_bind.

Local Lemma scalar_wfi_forced_supervisor_illegal_slot16_safe board mem s step_no info tw :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run (sail_scalar_physical_effects board) (Sail.shouldWakeForInterrupt tt)
    (s, mem) false (s, mem) tw ->
  ST.register_lookup sail_priv_reg s = ST.Supervisor ->
  @eq_vec 1 (Sail._get_Mstatus_TW (ST.register_lookup sail_mstatus_reg_wake s)) ('b"1") = true ->
  slot16_run reject_effects (Sail.run_hart_waiting step_no ST.WAIT_WFI info true)
    s (ST.Step_Execute (ST.Illegal_Instruction tt, info)) (sail_wake_active_state s).
Proof.
  intros HS Hnowake Hpriv HTW.
  destruct (ScalarAccessWfiIdleSlot16Trace.scalar_wfi_idle_wake_expected s HS)
    as (wake & t & Hlocal & Hsafe).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hlocal) as Hphysical.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hphysical Hnowake) as (-> & _ & _).
  eapply slot16_bind.
  - exists t. exact (conj Hlocal Hsafe).
  - cbn beta iota. cbn [Sail.get_config_print_instr].
    unfold sail_wake_active_state, sail_priv_reg, sail_mstatus_reg_wake in *.
    eexists. split.
    + eapply run_sail_sound with (fuel := 8%nat).
      cbn [run_sail with_registers ST.Defs.bind ST.Defs.bind0 ST.Interface.iMon_bind
        ST.Defs.returnm ST.returnM ST.Defs.read_reg ST.Defs.write_reg Sail.get_config_print_instr].
      rewrite (register_lookup_set_other (ST.R_HartState ST.hart_state)
        (ST.R_Privilege ST.cur_privilege) (ST.HART_ACTIVE tt) s) by reflexivity.
      rewrite Hpriv.
      cbn [with_registers ST.Defs.bind ST.Defs.bind0 ST.Interface.iMon_bind
        ST.Defs.returnm ST.returnM].
      rewrite (register_lookup_set_other (ST.R_HartState ST.hart_state)
        (ST.R_bitvector_64 ST.mstatus) (ST.HART_ACTIVE tt) s) by reflexivity.
      rewrite HTW. reflexivity.
    + repeat constructor; discriminate.
Qed.

Theorem sail_scalar_wfi_forced_supervisor_trap_certified
    ram_size i s mem s_irq info ti tw dest :
  let board := sail_rva20s64_board_config ram_size in
  let effects := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state s_irq in
  let cause := exception_code ExcIllegalInstr in
  let vector :=
    if bv_bit (ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s) (Z.to_N cause)
    then ST.register_lookup sail_stvec_reg s else ST.register_lookup sail_mtvec_reg s in
  input_exit_wait i = true ->
  input_tick i = (fun _ => true) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_WAITING (ST.WAIT_WFI, info) ->
  ST.register_lookup sail_priv_reg s = ST.Supervisor ->
  @eq_vec 1 (Sail._get_Mstatus_TW (ST.register_lookup sail_mstatus_reg_wake s)) ('b"1") = true ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None ->
  Sail.tvec_addr vector (Z_to_bv 64 cause) = Some dest ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  sail_run effects (Sail.shouldWakeForInterrupt tt) (sampled, mem) false (sampled, mem) tw ->
  (exists final trace, sail_macro_step effects (input_step_no i) (input_exit_wait i)
    (input_tick i) s mem false final mem trace /\ Forall scalar_pmp_slot16_event_safe trace) /\
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  intros board effects sampled cause vector Hexit Htick HS Hwaiting Hpriv HTW Htrigger Hvector
    Hupdate Hnowake.
  pose proof (sail_scalar_update_mip_slot16_safe_trace board s mem tt (s_irq, mem) ti HS Hupdate) as Hsafe_update.
  pose proof (sail_scalar_sample_after_update_mip_preserves_misa board s mem s_irq ti HS Hupdate) as HS_sampled.
  assert (Hwaiting_irq : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq =
    ST.HART_WAITING (ST.WAIT_WFI, info)).
  { rewrite <- (sample_retirement_lookup_other SailPostlude.sail_hart_state_reg s_irq eq_refl).
    exact (eq_trans (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      SailPostlude.sail_hart_state_reg HS eq_refl eq_refl Hupdate) Hwaiting). }
  assert (Hpriv_sampled : ST.register_lookup sail_priv_reg sampled = ST.Supervisor).
  { exact (eq_trans (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      sail_priv_reg HS eq_refl eq_refl Hupdate) Hpriv). }
  assert (HTW_sampled : @eq_vec 1
    (Sail._get_Mstatus_TW (ST.register_lookup sail_mstatus_reg_wake sampled)) ('b"1") = true).
  { unfold sampled.
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      sail_mstatus_reg_wake HS eq_refl eq_refl Hupdate).
    exact HTW. }
  destruct (scalar_wfi_forced_supervisor_illegal_slot16_safe board mem sampled
    (input_step_no i) info tw HS_sampled Hnowake Hpriv_sampled HTW_sampled)
    as (tb & Hbody & Hsafe_body).
  set (body := sail_wake_active_state sampled).
  assert (Hframe : forall r, ST.register_beq r SailPostlude.sail_hart_state_reg = false ->
      ST.register_beq r r_mip = false -> ST.register_beq r sail_minstret_increment_reg = false ->
      ST.register_lookup r body = ST.register_lookup r s).
  { intros r Hhart Hmip Hsample. unfold body, sail_wake_active_state, sampled.
    rewrite register_lookup_set_other by exact Hhart.
    exact (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti r HS Hmip Hsample Hupdate). }
  assert (Hactive : ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt).
  { unfold body, sail_wake_active_state. apply register_lookup_set_same. }
  assert (Hvec_body :
    Sail.tvec_addr (if bv_bit (ST.register_lookup (ST.R_bitvector_64 ST.medeleg) body) (Z.to_N cause)
     then ST.register_lookup sail_stvec_reg body else ST.register_lookup sail_mtvec_reg body)
    (Z_to_bv 64 cause) = Some dest).
  { rewrite (Hframe (ST.R_bitvector_64 ST.medeleg) eq_refl eq_refl eq_refl),
      (Hframe sail_stvec_reg eq_refl eq_refl eq_refl),
      (Hframe sail_mtvec_reg eq_refl eq_refl eq_refl).
    exact Hvector. }
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true).
  { rewrite (Hframe sail_r_misa eq_refl eq_refl eq_refl). exact HS. }
  assert (Hpriv_body : ST.register_lookup sail_priv_reg body = ST.Supervisor).
  { rewrite (Hframe sail_priv_reg eq_refl eq_refl eq_refl). exact Hpriv. }
  assert (Htrigger_body : ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None).
  { rewrite (Hframe SailPostlude.sail_written_trigger_index_reg eq_refl eq_refl eq_refl).
    exact Htrigger. }
  destruct (sail_scalar_illegal_instruction_ordinary_handler_slot16_safe_run board mem body
    PrivS info dest Hpriv_body HS_body Hvec_body Hactive Htrigger_body)
    as (trapped & th & Hhandler & Hsafe_handler & Hactive_trap & Htrigger_trap).
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hupdate)
    as Hupdate_register.
  pose proof (TryStepIllegal.lift_register_fragment effects mem _ _ _ _ _ _ Hbody) as Hbody_register.
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hhandler)
    as Hhandler_register.
  destruct (sail_try_step_nonretiring_from_handler_slot16_safe effects
    (input_step_no i) true s mem s_irq mem body mem trapped mem
    (ST.HART_WAITING (ST.WAIT_WFI, info)) _ _ ti tb th
    Hupdate_register Hwaiting_irq (NonretiringIllegal info) Hbody_register Hhandler_register
    Hactive_trap Htrigger_trap Hsafe_update Hsafe_body Hsafe_handler)
    as (ts & Hstep & Hsafe_step).
  pose proof (proj2 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hstep)
    as Hstep_physical.
  destruct (ScalarAccessClockSlot16Trace.scalar_pmp_slot16_clock_run reject_effects
    (interrupt_try_step_state trapped)) as (tc & Hclock & Hsafe_clock).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hclock) as Hclock_physical.
  assert (Hrun : sail_macro_step effects (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem false (tick_clock_state (interrupt_try_step_state trapped)) mem (ts ++ (tc ++ []))).
  { rewrite Hexit, Htick. unfold sail_macro_step, sail_macro_program.
    eapply sail_run_bind; [exact Hstep_physical|].
    cbn beta. eapply sail_run_bind; [exact Hclock_physical|constructor]. }
  assert (Hsafe : Forall scalar_pmp_slot16_event_safe (ts ++ (tc ++ []))).
  { rewrite app_nil_r. apply Forall_app. exact (conj Hsafe_step Hsafe_clock). }
  split.
  - exists (tick_clock_state (interrupt_try_step_state trapped)), (ts ++ (tc ++ [])).
    exact (conj Hrun Hsafe).
  - eapply scalar_pmp_slot16_round_safe_from_run; [exact Hrun|exact Hsafe].
Qed.
