(** * Slot 16 event safety for a clocked PMP address CSR round *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailScalarPhysicalBus ClockBridge PCBridge CsrComposition CsrEquiv_DecodeMscratch
  IrqEquivTimerProfile ScalarAccessPmpSlot16Trace ScalarAccessPmpcfgActiveSlot16Trace
  ScalarAccessPmpaddrIndexedCsr ScalarAccessPmpaddrCsrrwSlot16Trace
  ScalarAccessPmpaddrModifySlot16Trace ScalarAccessCsrClockSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem sail_scalar_pmpaddr_clocked_slot16_safe_trace
    board step_no exit_wait s mem s_irq fetched fetched_mem body body_mem
    index operand rd immediate modify reentrant info ti t_dispatch t_reenter
    t_fetch t_exec t_active waiting stepped stepped_mem t_step final final_mem trace :
  let effects := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state s_irq in
  let addr := scalar_pmpaddr_indexed_csr index in
  let op := scalar_pmpcfg_active_op modify in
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
  ST.register_lookup sail_priv_reg execution = ST.Machine ->
  (index < 16)%nat ->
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
    Help Hpriv_exec Hindex Hexec Hactive Hactive_after Htrigger Hstep Hmacro.
  assert (Hsafe_exec : Forall scalar_pmp_slot16_event_safe t_exec).
  { destruct modify as [clear|]; cbn [scalar_pmpcfg_active_op] in Hexec.
    - eapply scalar_sail_pmpaddr_modify_slot16_safe_trace; eassumption.
    - eapply scalar_sail_pmpaddr_csrrw_slot16_safe_trace; eassumption. }
  eapply sail_scalar_csr_clocked_slot16_safe_trace with
    (addr := scalar_pmpaddr_indexed_csr index) (op := scalar_pmpcfg_active_op modify)
    (s := s) (s_irq := s_irq); eassumption.
Qed.
