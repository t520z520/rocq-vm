(** * Ordinary Machine/Supervisor delivery and fixed-clock illegal instruction safety *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailMacro
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule ClockBridge PCBridge
  MachineRegisterEquiv IrqEquivTimerProfile TrapEquivEntry EcallEbreakEquiv IrqEquivTrapBoundary
  TrapEquivSupervisor TryStepIllegal ScalarAccessOrdinaryTrapHandler ScalarAccessSupervisorTrap
  ScalarAccessMachineExceptionSlot16Trace ScalarAccessSupervisorExceptionSlot16Trace
  ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessRetiredMacro
  ScalarAccessTryStepNonretiringSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_scalar_illegal_instruction_ordinary_handler_slot16_safe_run board mem s pm info dest :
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
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None ->
  exists trapped trace,
    sail_run (sail_scalar_physical_effects board) (Sail.handle_exception context)
      (s, mem) tt (trapped, mem) trace /\
    Forall scalar_pmp_slot16_event_safe trace /\
    ST.register_lookup SailPostlude.sail_hart_state_reg trapped = ST.HART_ACTIVE tt /\
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg trapped = None.
Proof.
  intros delegation cause delegated vector context Hpriv HS Hvec Hactive Htrigger.
  unfold vector in Hvec. destruct delegated eqn:Hdelegated.
  - destruct (sail_scalar_handle_address_exception_supervisor_slot16_safe_run board mem s pm
      delegation ExcIllegalInstr (ST.E_Illegal_Instr tt) (zext64 (ST.instr_info_instbits info)) dest
      ScalarIllegalInstr Hpriv HS eq_refl Hdelegated Hvec) as (trace & Hhandler & Hsafe).
    unfold context. rewrite scalar_illegal_instr_exception_context.
    eexists _, trace. split; [exact Hhandler|]. split; [exact Hsafe|].
    unfold put_sail_nextpc. rewrite !register_lookup_set_other by reflexivity.
    rewrite !supervisor_sync_store_state_frame by discriminate. exact (conj Hactive Htrigger).
  - destruct (sail_scalar_handle_address_exception_machine_slot16_safe_run board mem s pm
      delegation ExcIllegalInstr (ST.E_Illegal_Instr tt) (zext64 (ST.instr_info_instbits info)) dest
      ScalarIllegalInstr Hpriv HS eq_refl Hdelegated Hvec) as (trace & Hhandler & Hsafe).
    unfold context. rewrite scalar_illegal_instr_exception_context.
    eexists _, trace. split; [exact Hhandler|]. split; [exact Hsafe|].
    unfold put_sail_nextpc. rewrite !register_lookup_set_other by reflexivity.
    rewrite !sync_write_state_frame by discriminate. exact (conj Hactive Htrigger).
Qed.

Theorem sail_scalar_fixed_clock_illegal_round_slot16_safe ram_size i s mem s_irq s_body
    trapped info ti tb th :
  let board := sail_rva20s64_board_config ram_size in
  let effects := sail_scalar_physical_effects board in
  let context := Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
    (@Sail.zero_extend' 32 64 (ST.instr_info_instbits info)) in
  input_tick i = (fun _ => true) ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run effects (Sail.run_hart_active (input_step_no i)) (sample_retirement_state s_irq, mem)
    (ST.Step_Execute (ST.Illegal_Instruction tt, info)) (s_body, mem) tb ->
  sail_run effects (Sail.handle_exception context) (s_body, mem) tt (trapped, mem) th ->
  ST.register_lookup SailPostlude.sail_hart_state_reg trapped = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg trapped = None ->
  Forall scalar_pmp_slot16_event_safe ti ->
  Forall scalar_pmp_slot16_event_safe tb ->
  Forall scalar_pmp_slot16_event_safe th ->
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  intros board effects context Htick Hupdate Hactive Hbody Hhandler Hafter Hno_trigger
    Hsafe_update Hsafe_body Hsafe_handler.
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hupdate)
    as Hupdate_register.
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hbody)
    as Hbody_register.
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hhandler)
    as Hhandler_register.
  destruct (sail_macro_illegal_from_handler effects (input_step_no i) (input_exit_wait i)
    s mem s_irq mem s_body mem trapped mem (ST.HART_ACTIVE tt) info ti tb th
    Hupdate_register Hactive Hbody_register Hhandler_register Hafter Hno_trigger)
    as (expected & Hexpected).
  assert (Hcanonical : sail_macro_step effects (input_step_no i) (input_exit_wait i)
      (fun _ => true) s mem false (tick_clock_state (interrupt_try_step_state trapped)) mem expected).
  { unfold sail_macro_step in *. now apply ScalarAccessRetiredMacro.scalar_run_register_handler. }
  intros waiting final final_mem trace Hrun. rewrite Htick in Hrun.
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hcanonical)
    as (-> & _ & _ & _).
  eapply sail_scalar_macro_nonretiring_from_handler_slot16_safe_trace;
    try eassumption; constructor.
Qed.
