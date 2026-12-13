(** * Composing scalar CSR event certificates through a clocked round *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  CsrComposition CsrEquiv_DecodeMscratch ClockBridge PCBridge
  IrqEquivTimerProfile SailScalarPhysicalBus ScalarAccessCsrDecodeSymbolicComplete
  ScalarAccessPmpSlot16Trace ScalarAccessActiveBaseSlot16Trace
  ScalarAccessInterruptSlot16Trace ScalarAccessPendingSetSlot16Trace
  ScalarAccessUpdateMipRegisterFrame ScalarAccessUpdateMipSlot16Trace
  ScalarAccessTryStepSlot16Trace ScalarAccessClockSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_scalar_csr_active_slot16_safe_trace board step_no s mem fetched fetched_mem
    body body_mem addr operand rd immediate op reentrant
    t_irq t_reenter t_fetch t_exec result final trace :
  let effects := sail_scalar_physical_effects board in
  let raw := encode_csr_raw addr operand rd immediate op in
  let instruction := sail_csr_decoded addr operand rd immediate op in
  let execution := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  sail_run effects (Sail.dispatchInterrupt ST.Machine) (s, mem) None (s, mem) t_irq ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
    (s, mem) reentrant (s, mem) t_reenter ->
  sail_run effects (Sail.fetch tt) (s, mem) (ST.F_Base raw) (fetched, fetched_mem) t_fetch ->
  Forall scalar_pmp_slot16_event_safe t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  Forall scalar_pmp_slot16_event_safe t_exec ->
  sail_run effects (Sail.execute instruction) (execution, fetched_mem)
    Sail.RETIRE_SUCCESS (body, body_mem) t_exec ->
  sail_run effects (Sail.run_hart_active step_no) (s, mem) result final trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  cbn zeta.
  set (effects := sail_scalar_physical_effects board).
  set (raw := encode_csr_raw addr operand rd immediate op).
  set (instruction := sail_csr_decoded addr operand rd immediate op).
  set (execution := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  intros HS Hpriv Hirq Hreentrance Hfetch Hsafe_fetch Help Hsafe_exec Hexec Hrun.
  pose proof (sail_scalar_dispatch_machine_slot16_safe_trace _ _ _ _ _ _ HS Hirq) as Hsafe_irq.
  pose proof (sail_scalar_breakpoint_reentrance_slot16_safe_trace _ _ _ _ _ _ _ Hreentrance)
    as Hsafe_reentrance.
  assert (Hdecode : sail_run effects (Sail.ext_decode raw)
    (fetched, fetched_mem) instruction (fetched, fetched_mem) []).
  { unfold raw, instruction. rewrite scalar_sail_decode_csr_symbolic. constructor. }
  rewrite <- Hpriv in Hirq, Hreentrance.
  assert (Hnoextra : forall T (e : ST.exception) st, effects T (SI.ExtraOutcome e) st = None).
  { intros T e [regs memory]. reflexivity. }
  assert (Hread : forall r kind regs memory,
      effects _ (SI.RegRead r kind) (regs, memory) = Some (ST.register_lookup r regs, (regs, memory))).
  { reflexivity. }
  assert (Hwrite : forall r kind v regs memory,
      effects _ (SI.RegWrite r kind v) (regs, memory) = Some (tt, (ST.register_set r v regs, memory))).
  { reflexivity. }
  destruct (sail_run_hart_active_scalar_base_slot16_safe effects Hnoextra Hread Hwrite
      s mem fetched fetched_mem fetched fetched_mem body body_mem step_no raw instruction
      reentrant t_irq t_reenter t_fetch [] t_exec (outcome := Sail.RETIRE_SUCCESS) Hirq Hreentrance Hfetch Hdecode Help I
      Hexec Hsafe_irq Hsafe_reentrance Hsafe_fetch (Forall_nil _) Hsafe_exec)
    as (expected & Hexpected & Hsafe).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hexpected) as (_ & _ & ->).
  exact Hsafe.
Qed.

Theorem sail_scalar_csr_clocked_slot16_safe_trace
    board step_no exit_wait s mem s_irq fetched fetched_mem body body_mem
    addr operand rd immediate op reentrant info ti t_dispatch t_reenter
    t_fetch t_exec t_active waiting stepped stepped_mem t_step final final_mem trace :
  let effects := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state s_irq in
  let raw := encode_csr_raw addr operand rd immediate op in
  let execution := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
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
  sail_run effects (Sail.run_hart_active step_no)
    (sampled, mem) (ST.Step_Execute (ST.Retire_Success tt, info)) (body, body_mem) t_active ->
  ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None ->
  sail_run effects (Sail.try_step step_no exit_wait) (s, mem) waiting (stepped, stepped_mem) t_step ->
  sail_macro_step effects step_no exit_wait (fun _ => true) s mem waiting final final_mem trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  cbn zeta.
  intros Hmisa Hupdate Hactive_before Hpriv Hdispatch Hreenter Hfetch Hsafe_fetch
    Help Hsafe_exec Hexec Hactive Hactive_after Htrigger Hstep Hmacro.
  pose proof (sail_scalar_update_mip_slot16_safe_trace board s mem tt (s_irq, mem) ti Hmisa Hupdate)
    as Hsafe_update.
  pose proof (sail_scalar_sample_after_update_mip_preserves_misa board s mem s_irq ti Hmisa Hupdate)
    as Hmisa_sampled.
  assert (Hsafe_active : Forall scalar_pmp_slot16_event_safe t_active).
  { exact (sail_scalar_csr_active_slot16_safe_trace board step_no
      (sample_retirement_state s_irq) mem fetched fetched_mem body body_mem
      addr operand rd immediate op reentrant t_dispatch t_reenter t_fetch t_exec
      _ _ _ Hmisa_sampled Hpriv Hdispatch Hreenter Hfetch Hsafe_fetch Help Hsafe_exec Hexec Hactive). }
  assert (Hsafe_step : Forall scalar_pmp_slot16_event_safe t_step).
  { eapply sail_scalar_try_step_success_slot16_safe_trace; eassumption. }
  eapply sail_scalar_macro_append_clock_slot16_safe; eassumption.
Qed.
