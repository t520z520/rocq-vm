(** * From a successful active round to a slot 16 schedule certificate *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro MacroSchedule
  SailScalarPhysicalBus ClockBridge PCBridge CsrComposition CsrEquiv_DecodeMscratch
  IrqEquivTimerProfile TryStepSuccess ScalarAccessRetiredMacro
  ScalarAccessPmaRangeComposition ScalarAccessPmpSlot16Trace
  ScalarAccessTryStepSlot16Trace ScalarAccessClockSlot16Trace
  ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessCsrClockSlot16Trace
  ScalarAccessUpdateMipRegisterFrame ScalarAccessUpdateMipSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_scalar_certify_retired_slot16_round ram_size i s mem s_irq s_body body_mem info ti tb :
  let effects := sail_scalar_physical_effects (sail_rva20s64_board_config ram_size) in
  macro_ticks_once i ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run effects (Sail.run_hart_active (input_step_no i))
    (sample_retirement_state s_irq, mem)
    (ST.Step_Execute (ST.Retire_Success tt, info)) (s_body, body_mem) tb ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None ->
  Forall scalar_pmp_slot16_event_safe ti ->
  Forall scalar_pmp_slot16_event_safe tb ->
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  cbn zeta.
  intros Htick Hirq Hactive Hbody Hafter Hno_trigger Hsafe_irq Hsafe_body.
  set (board := sail_rva20s64_board_config ram_size) in *.
  apply ScalarAccessRetiredMacro.scalar_run_register_handler in Hirq, Hbody.
  destruct (sail_try_step_success_from_hart_state_slot16_safe
    (sail_scalar_physical_effects board) (input_step_no i) (input_exit_wait i)
    s mem s_irq mem s_body body_mem (ST.HART_ACTIVE tt) info ti tb
    Hirq Hactive Hbody Hafter Hno_trigger Hsafe_irq Hsafe_body)
    as (try_trace & Hstep & Hsafe_step).
  apply (proj2 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _)) in Hstep.
  set (stepped := successful_try_step_state s_body) in *.
  destruct (ScalarAccessClockSlot16Trace.scalar_pmp_slot16_clock_run reject_effects stepped)
    as (clock_trace & Hclock & Hsafe_clock).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board body_mem _ _ _ _ _ _ Hclock) as Hclock_physical.
  assert (Hmacro : sail_macro_step (sail_scalar_physical_effects board)
    (input_step_no i) (input_exit_wait i) (input_tick i)
    s mem false (tick_clock_state stepped) body_mem (try_trace ++ (clock_trace ++ nil))).
  { unfold sail_macro_step, sail_macro_program.
    eapply sail_run_bind; [exact Hstep|].
    cbn beta. rewrite (Htick false).
    eapply sail_run_bind; [exact Hclock_physical|constructor]. }
  eapply scalar_pmp_slot16_round_safe_from_run; [exact Hmacro|].
  apply Forall_app. split; [exact Hsafe_step|].
  apply Forall_app. split; [exact Hsafe_clock|constructor].
Qed.

Theorem sail_scalar_certify_csr_slot16_round
    ram_size i s mem s_irq fetched fetched_mem body body_mem
    addr operand rd immediate op reentrant info ti t_dispatch t_reenter
    t_fetch t_exec t_active :
  let effects := sail_scalar_physical_effects (sail_rva20s64_board_config ram_size) in
  let sampled := sample_retirement_state s_irq in
  let raw := encode_csr_raw addr operand rd immediate op in
  let execution := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  macro_ticks_once i ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.register_lookup sail_priv_reg sampled = ST.Machine ->
  sail_run effects (Sail.dispatchInterrupt ST.Machine)
    (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  sail_run effects (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, fetched_mem) t_fetch ->
  Forall scalar_pmp_slot16_event_safe t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  Forall scalar_pmp_slot16_event_safe t_exec ->
  sail_run effects (Sail.execute (sail_csr_decoded addr operand rd immediate op))
    (execution, fetched_mem) Sail.RETIRE_SUCCESS (body, body_mem) t_exec ->
  sail_run effects (Sail.run_hart_active (input_step_no i))
    (sampled, mem) (ST.Step_Execute (ST.Retire_Success tt, info)) (body, body_mem) t_active ->
  ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None ->
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  cbn zeta.
  intros Htick Hmisa Hupdate Hactive_before Hpriv Hdispatch Hreenter Hfetch Hsafe_fetch
    Help Hsafe_exec Hexec Hactive Hactive_after Htrigger.
  set (board := sail_rva20s64_board_config ram_size) in *.
  pose proof (sail_scalar_update_mip_slot16_safe_trace board s mem tt (s_irq, mem) ti Hmisa Hupdate)
    as Hsafe_update.
  pose proof (sail_scalar_sample_after_update_mip_preserves_misa board s mem s_irq ti Hmisa Hupdate)
    as Hmisa_sampled.
  pose proof (sail_scalar_csr_active_slot16_safe_trace board (input_step_no i)
    (sample_retirement_state s_irq) mem fetched fetched_mem body body_mem
    addr operand rd immediate op reentrant t_dispatch t_reenter t_fetch t_exec
    _ _ _ Hmisa_sampled Hpriv Hdispatch Hreenter Hfetch Hsafe_fetch Help Hsafe_exec Hexec Hactive)
    as Hsafe_active.
  exact (sail_scalar_certify_retired_slot16_round ram_size i s mem s_irq body body_mem info ti t_active
    Htick Hupdate Hactive_before Hactive Hactive_after Htrigger Hsafe_update Hsafe_active).
Qed.
