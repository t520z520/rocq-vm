(** * Trace safety of rejected implementation-reserved CSR execution *)
From Stdlib Require Import List.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailScalarPhysicalBus HartStateEquiv ClockBridge MachineRegisterEquiv ScalarAccessPmpSlot16Trace
  ScalarAccessPmpDeniedSlot16Trace ScalarAccessUndefinedCsrDenied.

Theorem sail_scalar_execute_undefined_custom_m_csr_slot16_safe_trace
    board s mem h operand rd immediate op result final trace :
  R_hart h s ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.execute (scalar_undefined_csr_insn scalar_unimplemented_custom_m_csr
      operand rd immediate op)) (s, mem) result final trace ->
  result = ST.Illegal_Instruction tt /\ final = (s, mem) /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hrelated Hrun.
  eapply (sail_scalar_execute_csr_check_denied_slot16_safe_trace board s mem
    scalar_unimplemented_custom_m_csr operand rd immediate op result final trace);
    [|exact Hrun].
  intro access.
  pose proof (R_hart_privilege _ _ Hrelated) as Hpriv.
  change (ST.register_lookup sail_priv_reg s = sail_privilege_of (hart_priv h)) in Hpriv.
  rewrite Hpriv.
  exact (sail_unimplemented_custom_m_csr_denied _ access).
Qed.
