(** * Retirement-counter frame for the actual ordinary illegal-instruction handler *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailMacro
  PCBridge ClockBridge EcallEbreakEquiv ScalarAccessSupervisorTrap
  SailScalarPhysicalBus MachineRegisterEquiv IrqEquivTimerProfile TrapEquivEntry TrapEquivSupervisor
  ScalarAccessOrdinaryTrapHandler ScalarAccessMachineExceptionSlot16Trace ScalarAccessSupervisorExceptionSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem sail_scalar_illegal_handler_preserves_minstret board mem s pm info dest trapped trace :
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
  ST.register_lookup sail_minstret_reg trapped = ST.register_lookup sail_minstret_reg s.
Proof.
  intros delegation cause delegated vector context Hpriv HS Hvec Hrun.
  unfold context in Hrun. rewrite scalar_illegal_instr_exception_context in Hrun.
  unfold vector in Hvec. destruct delegated eqn:Hdelegated.
  - destruct (sail_scalar_handle_address_exception_supervisor_slot16_safe_run board mem s pm
      delegation ExcIllegalInstr (ST.E_Illegal_Instr tt) (zext64 (ST.instr_info_instbits info)) dest
      ScalarIllegalInstr Hpriv HS eq_refl Hdelegated Hvec) as (expected & Hhandler & _).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hhandler) as (_ & Hstate & _).
    pose proof (f_equal fst Hstate) as Htrap. cbn [fst] in Htrap.
    rewrite Htrap. unfold put_sail_nextpc.
    rewrite register_lookup_set_other by reflexivity.
    apply supervisor_sync_store_state_frame; discriminate.
  - destruct (sail_scalar_handle_address_exception_machine_slot16_safe_run board mem s pm
      delegation ExcIllegalInstr (ST.E_Illegal_Instr tt) (zext64 (ST.instr_info_instbits info)) dest
      ScalarIllegalInstr Hpriv HS eq_refl Hdelegated Hvec) as (expected & Hhandler & _).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hhandler) as (_ & Hstate & _).
    pose proof (f_equal fst Hstate) as Htrap. cbn [fst] in Htrap.
    rewrite Htrap. unfold put_sail_nextpc.
    rewrite register_lookup_set_other by reflexivity.
    apply sync_write_state_frame; discriminate.
Qed.
