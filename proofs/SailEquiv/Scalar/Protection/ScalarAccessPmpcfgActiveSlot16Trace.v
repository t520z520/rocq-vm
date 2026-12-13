(** * Slot 16 event safety for executing a fetched packed PMP CSR *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  CsrComposition CsrEquiv_DecodeMscratch ClockBridge PCBridge
  IrqEquivTimerProfile SailScalarPhysicalBus ScalarAccessCauseModify
  ScalarAccessCsrDecodeSymbolicComplete ScalarAccessPmpcfgCsrWrite
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessActiveBaseSlot16Trace ScalarAccessInterruptSlot16Trace
  ScalarAccessPendingSetSlot16Trace ScalarAccessPmpcfgCsrrwSlot16Trace
  ScalarAccessPmpcfgModifySlot16Trace.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_pmpcfg_active_op (modify : option bool) : ST.csrop :=
  match modify with
  | None => ST.CSRRW
  | Some clear => scalar_cause_modify_op clear
  end.

Theorem sail_scalar_pmpcfg_active_slot16_safe_trace board step_no s mem fetched fetched_mem
    body body_mem second operand rd immediate modify reentrant
    t_irq t_reenter t_fetch t_exec result final trace :
  let effects := sail_scalar_physical_effects board in
  let addr := scalar_pmpcfg_csr_addr second in
  let op := scalar_pmpcfg_active_op modify in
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
  ST.register_lookup sail_priv_reg execution = ST.Machine ->
  scalar_pmp_slot16_not_tor_locked execution ->
  sail_run effects (Sail.execute instruction) (execution, fetched_mem)
    Sail.RETIRE_SUCCESS (body, body_mem) t_exec ->
  sail_run effects (Sail.run_hart_active step_no) (s, mem) result final trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  cbn zeta.
  set (effects := sail_scalar_physical_effects board).
  set (addr := scalar_pmpcfg_csr_addr second).
  set (op := scalar_pmpcfg_active_op modify).
  set (raw := encode_csr_raw addr operand rd immediate op).
  set (instruction := sail_csr_decoded addr operand rd immediate op).
  set (execution := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  intros HS Hpriv Hirq Hreentrance Hfetch Hsafe_fetch Help Hpriv_exec Hslot Hexec Hrun.
  pose proof (sail_scalar_dispatch_machine_slot16_safe_trace _ _ _ _ _ _ HS Hirq) as Hsafe_irq.
  pose proof (sail_scalar_breakpoint_reentrance_slot16_safe_trace _ _ _ _ _ _ _ Hreentrance)
    as Hsafe_reentrance.
  assert (Hsafe_exec : Forall scalar_pmp_slot16_event_safe t_exec).
  { destruct modify as [clear|]; unfold instruction, op, scalar_pmpcfg_active_op in Hexec.
    - eapply scalar_sail_pmpcfg_modify_slot16_safe_trace; eassumption.
    - eapply scalar_sail_pmpcfg_csrrw_slot16_safe_trace; eassumption. }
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
