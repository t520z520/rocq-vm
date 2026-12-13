(** * Commit the actual illegal-instruction handler destination at the clock boundary *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailMacro
  PCBridge ClockBridge IrqEquivTrapBoundary TryStepIllegal
  SailScalarPhysicalBus MachineRegisterEquiv IrqEquivTimerProfile TrapEquivEntry TrapEquivSupervisor
  ScalarAccessOrdinaryTrapHandler ScalarAccessMachineExceptionSlot16Trace ScalarAccessSupervisorExceptionSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem sail_macro_active_illegal_handler_endpoint {B}
    (fallback : effect_handler_on (ST.regstate * B)) step_no exit_wait
    s b s_irq b_irq s_body b_body trapped b_trap info ti tb th
    waiting final final_mem trace :
  let handle := with_registers_and_bus fallback in
  let context := Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
    (@Sail.zero_extend' 32 64 (ST.instr_info_instbits info)) in
  sail_run handle (Sail.update_mip tt) (s, b) tt (s_irq, b_irq) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.run_hart_active step_no) (sample_retirement_state s_irq, b_irq)
    (ST.Step_Execute (ST.Illegal_Instruction tt, info)) (s_body, b_body) tb ->
  sail_run handle (Sail.handle_exception context) (s_body, b_body) tt (trapped, b_trap) th ->
  ST.register_lookup SailPostlude.sail_hart_state_reg trapped = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg trapped = None ->
  sail_macro_step handle step_no exit_wait (fun _ => true) s b waiting final final_mem trace ->
  waiting = false /\ final_mem = b_trap /\
  sail_pc final = sail_nextpc trapped /\
  ST.register_lookup sail_minstret_reg final = ST.register_lookup sail_minstret_reg trapped.
Proof.
  intros handle context Hirq Hactive Hbody Hhandler Hafter Hno_trigger Hrun.
  destruct (sail_macro_illegal_from_handler fallback step_no exit_wait
    s b s_irq b_irq s_body b_body trapped b_trap (ST.HART_ACTIVE tt) info ti tb th
    Hirq Hactive Hbody Hhandler Hafter Hno_trigger) as (expected & Hexpected).
  destruct (sail_macro_step_deterministic handle step_no exit_wait (fun _ => true) s b
    waiting final final_mem trace false (tick_clock_state (interrupt_try_step_state trapped)) b_trap
    expected Hrun Hexpected) as (-> & -> & -> & _).
  split; [reflexivity|]. split; [reflexivity|]. split.
  - unfold sail_pc, interrupt_try_step_state.
    rewrite tick_clock_lookup_other by reflexivity.
    unfold SailPostlude.sail_postlude_dispatch_state.
    rewrite SailPostlude.sail_postlude_dispatch_lookup_other by reflexivity.
    apply sail_pc_put_pc.
  - apply interrupt_tick_minstret.
Qed.

Theorem sail_scalar_illegal_handler_nextpc board mem s pm info dest trapped trace :
  let delegation := ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s in
  let cause := exception_code ExcIllegalInstr in
  let delegated := (negb (bool_decide (pm = PrivM)) && bv_bit delegation (Z.to_N cause))%bool in
  let vector := if delegated then ST.register_lookup sail_stvec_reg s
    else ST.register_lookup sail_mtvec_reg s in
  let context := Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
    (@Sail.zero_extend' 32 64 (ST.instr_info_instbits info)) in
  ST.register_lookup sail_priv_reg s = sail_privilege_of pm ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  Sail.tvec_addr vector (Z_to_bv 64 cause) = Some dest ->
  sail_run (sail_scalar_physical_effects board) (Sail.handle_exception context)
    (s, mem) tt (trapped, mem) trace ->
  sail_nextpc trapped = dest.
Proof.
  intros delegation cause delegated vector context Hpriv HS Hvec Hrun.
  unfold context in Hrun. rewrite scalar_illegal_instr_exception_context in Hrun.
  unfold vector in Hvec. destruct delegated eqn:Hdelegated.
  - destruct (sail_scalar_handle_address_exception_supervisor_slot16_safe_run board mem s pm
      delegation ExcIllegalInstr (ST.E_Illegal_Instr tt) (zext64 (ST.instr_info_instbits info)) dest
      ScalarIllegalInstr Hpriv HS eq_refl Hdelegated Hvec) as (expected & Hhandler & _).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hhandler) as (_ & Hstate & _).
    pose proof (f_equal fst Hstate) as Htrap. cbn [fst] in Htrap.
    rewrite Htrap. apply sail_nextpc_put_nextpc.
  - destruct (sail_scalar_handle_address_exception_machine_slot16_safe_run board mem s pm
      delegation ExcIllegalInstr (ST.E_Illegal_Instr tt) (zext64 (ST.instr_info_instbits info)) dest
      ScalarIllegalInstr Hpriv HS eq_refl Hdelegated Hvec) as (expected & Hhandler & _).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hhandler) as (_ & Hstate & _).
    pose proof (f_equal fst Hstate) as Htrap. cbn [fst] in Htrap.
    rewrite Htrap. apply sail_nextpc_put_nextpc.
Qed.
