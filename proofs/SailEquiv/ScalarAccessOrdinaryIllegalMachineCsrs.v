(** * Machine trap CSR values at the actual illegal-instruction clock boundary *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailMacro
  PCBridge ClockBridge IrqEquivTrapBoundary TryStepIllegal
  SailScalarPhysicalBus MachineRegisterEquiv IrqEquivTimerProfile TrapEquivEntry TrapEquivSupervisor
  EcallEbreakEquiv ScalarAccessRetiredMacro ScalarAccessOrdinaryTrapHandler ScalarAccessMachineExceptionSlot16Trace ScalarAccessSupervisorExceptionSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Lemma scalar_illegal_machine_trap_csr_frame r s dest :
  ST.register_beq r sail_mtime_reg = false ->
  ST.register_beq r sail_mcycle_reg = false ->
  ST.register_beq r SailPostlude.sail_written_event_index_reg = false ->
  ST.register_beq r sail_pc_reg = false ->
  ST.register_beq r sail_nextpc_reg = false ->
  ST.register_lookup r (tick_clock_state (interrupt_try_step_state (put_sail_nextpc s dest))) =
  ST.register_lookup r s.
Proof.
  intros Hmtime Hcycle Htrigger Hpc Hnext.
  rewrite tick_clock_lookup_other by assumption.
  unfold interrupt_try_step_state.
  rewrite SailPostlude.sail_postlude_dispatch_lookup_other by assumption.
  unfold put_sail_pc, put_sail_nextpc.
  rewrite !register_lookup_set_other by assumption.
  reflexivity.
Qed.

Theorem sail_scalar_illegal_machine_csr_endpoint board mem step_no exit_wait
    s s_irq s_body pm info dest trapped final ti tb th trace :
  let handle := sail_scalar_physical_effects board in
  let code := exception_code ExcIllegalInstr in
  let tval := zext64 (ST.instr_info_instbits info) in
  let context := Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
    (@Sail.zero_extend' 32 64 (ST.instr_info_instbits info)) in
  ST.register_lookup sail_priv_reg s_body = sail_privilege_of pm ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_body)) ('b"1") = true ->
  (negb (bool_decide (pm = PrivM)) &&
    bv_bit (ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s_body) (Z.to_N code))%bool = false ->
  Sail.tvec_addr (ST.register_lookup sail_mtvec_reg s_body) (Z_to_bv 64 code) = Some dest ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.run_hart_active step_no) (sample_retirement_state s_irq, mem)
    (ST.Step_Execute (ST.Illegal_Instruction tt, info)) (s_body, mem) tb ->
  sail_run handle (Sail.handle_exception context) (s_body, mem) tt (trapped, mem) th ->
  ST.register_lookup SailPostlude.sail_hart_state_reg trapped = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg trapped = None ->
  sail_macro_step handle step_no exit_wait (fun _ => true) s mem false final mem trace ->
  ST.register_lookup (ST.R_Privilege ST.cur_privilege) final = ST.Machine /\
  ST.register_lookup EcallEbreakEquiv.sail_mepc_reg final = sail_pc s_body /\
  ST.register_lookup EcallEbreakEquiv.sail_mcause_reg final = Z_to_bv 64 code /\
  ST.register_lookup EcallEbreakEquiv.sail_mtval_reg final = tval.
Proof.
  intros handle code tval context Hpriv HS Hmachine Hvec Hirq Hactive Hbody Hhandler
    Hafter Hno_trigger Hrun.
  pose proof Hhandler as Hcontext.
  unfold context in Hcontext. rewrite scalar_illegal_instr_exception_context in Hcontext.
  destruct (sail_scalar_handle_address_exception_machine_slot16_safe_run board mem s_body pm
    (ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s_body)
    ExcIllegalInstr (ST.E_Illegal_Instr tt) tval dest
    ScalarIllegalInstr Hpriv HS eq_refl Hmachine Hvec) as (expected & Hhandler_expected & _).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hcontext Hhandler_expected) as (_ & Hstate & _).
  pose proof (f_equal fst Hstate) as Htrap. cbn [fst] in Htrap.
  apply (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _))
    in Hirq, Hbody, Hhandler.
  destruct (sail_macro_illegal_from_handler (sail_scalar_physical_effects board)
    step_no exit_wait s mem s_irq mem s_body mem trapped mem (ST.HART_ACTIVE tt) info ti tb th
    Hirq Hactive Hbody Hhandler Hafter Hno_trigger) as (expected_macro & Hmacro).
  assert (Hactual : sail_macro_step handle step_no exit_wait (fun _ => true)
    s mem false (tick_clock_state (interrupt_try_step_state trapped)) mem expected_macro).
  { exact (proj2 (ScalarAccessRetiredMacro.scalar_run_register_handler board bool
      (sail_macro_program step_no exit_wait (fun _ => true))
      (s, mem) false (tick_clock_state (interrupt_try_step_state trapped), mem) expected_macro) Hmacro). }
  destruct (sail_macro_step_deterministic handle step_no exit_wait (fun _ => true)
    s mem false final mem trace false (tick_clock_state (interrupt_try_step_state trapped))
    mem expected_macro Hrun Hactual) as (_ & -> & _ & _).
  rewrite Htrap.
  repeat match goal with |- _ /\ _ => split end;
    rewrite scalar_illegal_machine_trap_csr_frame by reflexivity.
  - apply sync_write_state_priv.
  - apply sync_write_state_mepc.
  - rewrite sync_write_state_mcause, sync_post_mcause_eq. reflexivity.
  - apply sync_write_state_mtval.
Qed.
