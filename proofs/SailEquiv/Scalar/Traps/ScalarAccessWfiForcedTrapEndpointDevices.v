(** * Architectural endpoint of a scheduled Supervisor WFI trap *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro MacroSchedule ClockBridge SailPhysicalBus SailScalarPhysicalBus
  IrqEquivTimerProfile SailIrqUpdate TrapEquivEntry TrapEquivSupervisor IrqEquivTrapBoundary
  WfiEquivWake TryStepIllegal ScalarAccessRetiredMacro ScalarAccessPmaRangeComposition
  ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessUpdateMipSlot16Trace ScalarAccessUpdateMipRegisterFrame
  ScalarAccessWfiIdleSlot16Trace ScalarAccessOrdinaryIllegalSlot16Trace
  ScalarAccessTryStepNonretiringSlot16Trace ScalarAccessClockSlot16Trace.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv MachineRegisterEquiv
  WfiEquiv_WakeMacro PrivEquiv_MretSretMacro ScalarAccessOrdinaryTrapHandler ScalarAccessOrdinaryTrapState
  ScalarAccessWfiForcedTrapSlot16Trace ScalarAccessOrdinaryTrapBoardFrame
  ScalarAccessBoardControls ScalarAccessSourceBoardMacro SailBoardInputs ClintEquiv_Profile SigEquiv
  EcallEbreakEquiv ScalarAccessSupervisorTrap ScalarAccessTrappedMacro PCBridge FenceEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Opaque supervisor_sync_store_state sync_write_state.

Theorem scalar_forced_wfi_supervisor_trap_endpoint_with_devices
    ram_size i h s mem s_irq info ti tw dest :
  let board := sail_rva20s64_board_config ram_size in
  let effects := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state s_irq in
  let active := set_wait h false in
  let body := sail_wake_active_state sampled in
  let cause := exception_code ExcIllegalInstr in
  let addr := zext64 (ST.instr_info_instbits info) in
  let delegated := bv_bit (csr_medeleg (hart_csr h)) (Z.to_N cause) in
  let source_vector := if delegated then csr_stvec (hart_csr h) else csr_mtvec (hart_csr h) in
  let vector := if bv_bit (ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s) (Z.to_N cause)
    then ST.register_lookup sail_stvec_reg s else ST.register_lookup sail_mtvec_reg s in
  input_exit_wait i = true ->
  input_tick i = (fun _ => true) ->
  R_hart h s_irq ->
  hart_priv h = PrivS ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_WAITING (ST.WAIT_WFI, info) ->
  @eq_vec 1 (Sail._get_Mstatus_TW (ST.register_lookup sail_mstatus_reg_wake s)) ('b"1") = true ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None ->
  Sail.tvec_addr vector (Z_to_bv 64 cause) = Some dest ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  sail_run effects (Sail.shouldWakeForInterrupt tt) (sampled, mem) false (sampled, mem) tw ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  (delegated = false -> bv_bit (csr_mstatus (hart_csr h)) 39 = false /\
    bv_bit (csr_mstatus (hart_csr h)) 38 = false) ->
  (bv_extract 0 2 source_vector = Z_to_bv 2 0 \/ bv_extract 0 2 source_vector = Z_to_bv 2 1) ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) body)
    (if delegated then ST.Supervisor else ST.Machine) = ('b"0") ->
  exists final trace, sail_macro_step effects (input_step_no i) (input_exit_wait i)
    (input_tick i) s mem false final mem trace /\ R_hart (apply_trap h false cause addr) final /\
    scalar_board_controls_preserved s final /\
    ST.register_lookup sail_tlb_reg final = ST.register_lookup sail_tlb_reg s /\
    (forall sys, R_sail_board_devices sys s ->
      R_sail_board_devices (scalar_source_board_tick sys) final).
Proof.
  intros board effects sampled active body cause addr delegated source_vector vector
    Hexit Htick Hrel Hpriv_source HS Hwaiting HTW Htrigger Hvector Hupdate Hnowake
    HEPC Hsd Hmachine Hvec Hclock_gate.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Supervisor).
  { pose proof (R_hart_privilege _ _ Hrel) as Hrelated.
    unfold R_privilege in Hrelated. rewrite Hpriv_source in Hrelated.
    rewrite <- (sail_scalar_sample_after_update_mip_register_frame
      board s mem s_irq ti sail_priv_reg HS eq_refl eq_refl Hupdate).
    rewrite sample_retirement_lookup_other by reflexivity. exact Hrelated. }
  assert (Hselect : (negb (bool_decide (hart_priv active = PrivM)) &&
      bv_bit (csr_medeleg (hart_csr active)) (Z.to_N cause))%bool = delegated).
  { unfold active, delegated. change (hart_priv (set_wait h false)) with (hart_priv h).
    change (hart_csr (set_wait h false)) with (hart_csr h).
    rewrite Hpriv_source. reflexivity. }
  rewrite <- Hselect in Hmachine, Hclock_gate.
  unfold source_vector in Hvec. rewrite <- Hselect in Hvec.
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
  destruct (ScalarAccessWfiForcedTrapSlot16Trace.scalar_wfi_forced_supervisor_illegal_slot16_safe board mem sampled
    (input_step_no i) info tw HS_sampled Hnowake Hpriv_sampled HTW_sampled)
    as (tb & Hbody & Hsafe_body).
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
  assert (Hbody_rel : R_hart active body).
  { unfold active, body, sampled. apply R_hart_set_wfi_active.
    exact (R_hart_sample_retirement h s_irq Hrel). }
  destruct (scalar_address_exception_postlude_agrees board mem active body ExcIllegalInstr
    (ST.E_Illegal_Instr tt) addr ScalarIllegalInstr Hbody_rel eq_refl HS_body HEPC Hsd
    Hmachine Hvec Hclock_gate) as (related & u & Hrelated & Hhandler_eq & _ & _ & Hendpoint).
  change (sail_run effects
    (Sail.handle_exception (Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
      (@Sail.zero_extend' 32 64 (ST.instr_info_instbits info))))
    (body, mem) tt (related, mem) u) in Hrelated.
  pose proof (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hhandler Hrelated)
    as (_ & Hstate & _).
  pose proof (f_equal fst Hstate) as Hsame_handler.
  cbn in Hsame_handler. subst related.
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
    as (ts & Hstep & _).
  pose proof (proj2 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hstep)
    as Hstep_physical.
  destruct (ScalarAccessClockSlot16Trace.scalar_pmp_slot16_clock_run reject_effects
    (interrupt_try_step_state trapped)) as (tc & Hclock & _).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hclock) as Hclock_physical.
  exists (tick_clock_state (interrupt_try_step_state trapped)), (ts ++ (tc ++ [])).
  split.
  - rewrite Hexit, Htick. unfold sail_macro_step, sail_macro_program.
    eapply sail_run_bind; [exact Hstep_physical|].
    cbn beta. eapply sail_run_bind; [exact Hclock_physical|constructor].
  - assert (Hsame : apply_trap active false cause addr = apply_trap h false cause addr).
    { unfold active, apply_trap. cbn [set_wait hart_csr hart_priv hart_pc].
      destruct (take_trap (hart_csr h) (hart_priv h)
        (hart_pc h) false cause addr) as [[p pc] cs]. reflexivity. }
    split; [rewrite <- Hsame, Hsame_handler; exact Hendpoint|].
    assert (Hbody_devices : forall sys, R_sail_board_devices sys s -> R_sail_board_devices sys body).
    { intros sys [[Hmsip Hcmp Htime] Hsig].
      constructor.
      - constructor; rewrite Hframe by reflexivity; assumption.
      - unfold R_sail_sig in *. now rewrite !Hframe by reflexivity. }
    set (is_delegated := (negb (bool_decide (hart_priv active = PrivM)) &&
      bv_bit (csr_medeleg (hart_csr active)) (Z.to_N (exception_code ExcIllegalInstr)))%bool) in Hsame_handler.
    split.
    + intros r Hin.
      rewrite Hsame_handler.
      unfold scalar_board_control_registers in Hin.
      repeat destruct Hin as [<-|Hin]; try contradiction.
      all: rewrite scalar_trap_macro_lookup_other by reflexivity.
      all: match goal with
        | |- ST.register_lookup ?r _ = _ => transitivity (ST.register_lookup r body)
        end;
        [destruct is_delegated;
          [apply supervisor_sync_store_state_frame | apply sync_write_state_frame];
          discriminate | apply Hframe; reflexivity].
    + split.
      * rewrite Hsame_handler, scalar_trap_macro_lookup_other by reflexivity.
        transitivity (ST.register_lookup sail_tlb_reg body).
        { destruct is_delegated;
            [apply supervisor_sync_store_state_frame | apply sync_write_state_frame]; discriminate. }
        apply Hframe; reflexivity.
      * intros sys Hsys.
        rewrite Hsame_handler.
        destruct (proj1 (scalar_address_trap_board_frame sys (apply_trap h false cause addr)
          (sys_ram sys) body (hart_priv active) cause addr (hart_pc (apply_trap active false cause addr))
          (negb (bool_decide (hart_priv active = PrivM)) &&
            bv_bit (csr_medeleg (hart_csr active)) (Z.to_N cause))%bool
          (Hbody_devices sys Hsys))) as [Hclint Hsig].
        constructor; assumption.
Qed.
