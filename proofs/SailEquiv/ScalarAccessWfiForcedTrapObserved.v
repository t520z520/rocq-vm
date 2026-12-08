(** * Observed trap on a forced Supervisor WFI exit *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome SailStepObservation BoundaryOutcomeAgreement MacroSchedule ClockBridge SailPhysicalBus SailScalarPhysicalBus
  IrqEquivTimerProfile SailIrqUpdate TrapEquivEntry TrapEquivSupervisor IrqEquivTrapBoundary
  WfiEquivWake TryStepIllegal ScalarAccessRetiredMacro ScalarAccessPmaRangeComposition
  ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessUpdateMipSlot16Trace ScalarAccessUpdateMipRegisterFrame
  ScalarAccessWfiForcedTrapSlot16Trace ScalarAccessOrdinaryIllegalSlot16Trace
  ScalarAccessTryStepNonretiringSlot16Trace ScalarAccessClockSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude WfiEquiv.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_scalar_wfi_forced_supervisor_trap_observed_certified
    ram_size i s mem s_irq info ti tw dest :
  let board := sail_rva20s64_board_config ram_size in
  let effects := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state s_irq in
  let context := Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
    (@Sail.zero_extend' 32 64 (ST.instr_info_instbits info)) in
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
    (input_tick i) s mem false final mem trace /\ Forall scalar_pmp_slot16_event_safe trace /\
    sail_macro_observes_hart_outcome effects (input_step_no i) (input_exit_wait i)
      s mem false trace (sail_exception_outcome context)) /\
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  intros board effects sampled context cause vector Hexit Htick HS Hwaiting Hpriv HTW Htrigger
    Hvector Hupdate Hnowake.
  destruct (sail_scalar_wfi_forced_supervisor_trap_certified ram_size i s mem s_irq
    info ti tw dest Hexit Htick HS Hwaiting Hpriv HTW Htrigger Hvector Hupdate Hnowake)
    as ((final & trace & Hrun & Hsafe) & Hround).
  pose proof (sail_scalar_sample_after_update_mip_preserves_misa board s mem s_irq ti HS Hupdate) as HS_sampled.
  assert (Hwaiting_sample : ST.register_lookup SailPostlude.sail_hart_state_reg sampled =
    ST.HART_WAITING (ST.WAIT_WFI, info)).
  { exact (eq_trans (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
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
  destruct (ScalarAccessWfiForcedTrapSlot16Trace.scalar_wfi_forced_supervisor_illegal_slot16_safe
    board mem sampled (input_step_no i) info tw HS_sampled Hnowake Hpriv_sampled HTW_sampled)
    as (tb & Hbody & _).
  set (body := sail_wake_active_state sampled).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hbody) as Hbody_physical.
  pose proof Hrun as Hcanonical. rewrite Hexit, Htick in Hcanonical.
  destruct (SailPostlude.sail_read_reg_runs reject_effects s_irq ClockBridge.sail_priv_reg)
    as (t_priv & Hpriv_read).
  destruct (sail_retire_gate_runs reject_effects s_irq
    (ST.register_lookup ClockBridge.sail_priv_reg s_irq)) as (t_gate & Hgate).
  destruct (SailPostlude.sail_read_reg_runs reject_effects sampled
    SailPostlude.sail_hart_state_reg) as (t_status & Hstatus).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hpriv_read) as Hpriv_board.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hgate) as Hgate_board.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hstatus) as Hstatus_board.
  assert (Hknown : exists prefix, sail_run effects
    (sail_try_step_dispatch (input_step_no i) true) (s, mem)
    (ST.Step_Execute (ST.Illegal_Instruction tt, info)) (body, mem) prefix).
  { eexists. unfold sail_try_step_dispatch, ST.Defs.bind0.
    eapply sail_run_bind.
    { eapply sail_run_bind; [exact Hupdate|exact Hpriv_board]. }
    eapply sail_run_bind; [exact Hgate_board|].
    eapply sail_run_bind.
    { eapply sail_run_bind; [|exact Hstatus_board].
      econstructor; [reflexivity|constructor]. }
    rewrite Hwaiting_sample. exact Hbody_physical. }
  destruct Hknown as (prefix & Hknown).
  destruct (sail_macro_step_dispatch_from_run effects (input_step_no i) true
    (fun _ => true) s mem false final mem trace Hcanonical)
    as (step & middle & before & after & Hprefix & Htrace).
  pose proof (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hknown Hprefix)
    as (Hsame_step & _ & _).
  subst step.
  assert (Hobserved : sail_macro_observes_hart_outcome effects (input_step_no i) true
    s mem false trace
    (sail_exception_outcome context)).
  { unfold sail_macro_observes_hart_outcome.
    exists (observe_sail_macro_outcome (ST.register_lookup SailPostlude.sail_hart_state_reg s)
      true false (ST.Step_Execute (ST.Illegal_Instruction tt, info))).
    split.
    - split; [reflexivity|]. exists (ST.Step_Execute (ST.Illegal_Instruction tt, info)), middle, before, after.
      split; [exact Hprefix|]. split; [exact Htrace|reflexivity].
    - reflexivity. }
  split; [|exact Hround].
  exists final, trace. rewrite Hexit. rewrite Hexit in Hrun.
  exact (conj Hrun (conj Hsafe Hobserved)).
Qed.
