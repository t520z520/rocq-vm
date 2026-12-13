(** * Canonical active execution for a rejected PMP CSR *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ActiveOpImm PCBridge ClockBridge
  CsrComposition CsrEquiv_DecodeMscratch SailScalarPhysicalBus
  ScalarAccessCsrDecodeSymbolicComplete ScalarAccessPmaRangeComposition
  ScalarAccessPmpSlot16Trace ScalarAccessActiveBaseSlot16Trace ScalarAccessInterruptSlot16Trace
  ScalarAccessPmpDeniedSlot16Trace.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_scalar_csr_denied_active_slot16_safe_run board step_no s mem fetched fetched_mem
    addr operand rd immediate op reentrant t_dispatch t_reenter t_fetch :
  let effects := sail_scalar_physical_effects board in
  let priv := ST.register_lookup sail_priv_reg s in
  let raw := encode_csr_raw addr operand rd immediate op in
  let instruction := sail_csr_decoded addr operand rd immediate op in
  let execution := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  sail_run effects (Sail.dispatchInterrupt priv) (s, mem) None (s, mem) t_dispatch ->
  Forall scalar_pmp_slot16_event_safe t_dispatch ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint priv)
    (s, mem) reentrant (s, mem) t_reenter ->
  sail_run effects (Sail.fetch tt) (s, mem) (ST.F_Base raw) (fetched, fetched_mem) t_fetch ->
  Forall scalar_pmp_slot16_event_safe t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  (forall access, Sail.check_CSR_result addr (ST.register_lookup sail_priv_reg execution) access =
    ST.returnM (ST.CSR_Illegal tt)) ->
  exists trace, sail_run effects (Sail.run_hart_active step_no)
    (s, mem)
    (ST.Step_Execute (ST.Illegal_Instruction tt, active_base_instruction_info s raw instruction reentrant))
    (execution, fetched_mem) trace /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros effects priv raw instruction execution Hdispatch Hsafe_dispatch Hreenter Hfetch
    Hsafe_fetch Help Hdenied.
  pose proof (sail_scalar_breakpoint_reentrance_slot16_safe_trace _ _ _ _ _ _ _ Hreenter)
    as Hsafe_reenter.
  destruct (sail_execute_csr_check_denied_slot16_safe_run reject_effects execution
    addr operand rd immediate op Hdenied) as (t_exec & Hexec & Hsafe_exec).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board fetched_mem _ _ _ _ _ _ Hexec) as Hphysical.
  assert (Hdecode : sail_run effects (Sail.ext_decode raw)
    (fetched, fetched_mem) instruction (fetched, fetched_mem) []).
  { unfold raw, instruction. rewrite scalar_sail_decode_csr_symbolic. constructor. }
  exact (sail_run_hart_active_scalar_base_slot16_safe effects
    ltac:(intros T e [regs memory]; reflexivity) ltac:(reflexivity) ltac:(reflexivity)
    s mem fetched fetched_mem fetched fetched_mem execution fetched_mem step_no raw instruction
    reentrant t_dispatch t_reenter t_fetch [] t_exec
    (outcome := ST.Illegal_Instruction tt) Hdispatch Hreenter Hfetch Hdecode Help I
    Hphysical Hsafe_dispatch Hsafe_reenter Hsafe_fetch (Forall_nil _) Hsafe_exec).
Qed.
