(** * Construct the actual clocked illegal-instruction round from its active result *)
From Stdlib Require Import ZArith.
From SailStdpp Require Import Values Operators_mwords.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailScalarPhysicalBus ClockBridge TrapEquivEntry EcallEbreakEquiv IrqEquivTimerProfile
  CsrComposition BoundaryOutcomeAgreement IrqEquivTrapBoundary ScalarAccessOrdinaryTrapHandler
  ScalarAccessOrdinaryIllegalSlot16Trace ScalarAccessIllegalDispatch.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem sail_scalar_actual_machine_illegal_round_from_active
    board step_no s s_irq mem body info raw ti tb dest :
  let effects := sail_scalar_physical_effects board in
  ST.instr_info_instbits info = raw ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run effects (Sail.run_hart_active step_no) (sample_retirement_state s_irq, mem)
    (ST.Step_Execute (ST.Illegal_Instruction tt, info)) (body, mem) tb ->
  ST.register_lookup sail_priv_reg body = ST.Machine ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true ->
  Sail.tvec_addr (ST.register_lookup sail_mtvec_reg body) (Z_to_bv 64 (exception_code ExcIllegalInstr)) =
    Some dest ->
  ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None ->
  exists final trace,
    sail_macro_step effects step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome effects step_no false s mem false trace
      (HTrap false (exception_code ExcIllegalInstr) (zext64 raw)).
Proof.
  intros effects Hbits Hupdate Hactive Hbody Hpriv HS Hvec Hbody_active Htrigger.
  destruct (sail_scalar_illegal_instruction_ordinary_handler_slot16_safe_run board mem body
    PrivM info dest Hpriv HS Hvec Hbody_active Htrigger)
    as (handler & th & Hhandler & _ & Hhandler_active & Hhandler_trigger).
  rewrite Hbits in Hhandler.
  destruct (scalar_sail_illegal_macro_observed_from_handler board step_no s mem s_irq body handler
    info raw ti tb th Hbits Hupdate Hactive Hbody Hhandler Hhandler_active Hhandler_trigger)
    as (trace & Hrun & Hlabel).
  exists (tick_clock_state (interrupt_try_step_state handler)), trace.
  split; [exact Hrun|].
  pose proof (scalar_illegal_instr_exception_context raw) as Hcontext.
  change (Sail.make_instr_exception_context (ST.E_Illegal_Instr tt) (zext64 raw) =
    scalar_address_exception_context (ST.E_Illegal_Instr tt) (zext64 raw)) in Hcontext.
  rewrite Hcontext in Hlabel.
  rewrite (scalar_address_exception_outcome ExcIllegalInstr (ST.E_Illegal_Instr tt)
    (zext64 raw) ScalarIllegalInstr) in Hlabel.
  exact Hlabel.
Qed.
