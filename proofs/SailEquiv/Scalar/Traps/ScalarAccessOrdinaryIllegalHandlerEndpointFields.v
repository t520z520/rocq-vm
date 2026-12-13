(** Endpoint fields directly from a live machine-mode illegal handler. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge ClockBridge
  IrqEquivTrapBoundary IrqEquivTimerProfile SailRunDeterminism SailScalarPhysicalBus TrapEquivEntry EcallEbreakEquiv
  ScalarAccessOrdinaryTrapHandler ScalarAccessMachineExceptionSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude.
Open Scope Z_scope.

Local Lemma scalar_cold_illegal_register_frame r s dest :
  ST.register_beq r sail_mtime_reg = false ->
  ST.register_beq r sail_mcycle_reg = false ->
  ST.register_beq r SailPostlude.sail_written_event_index_reg = false ->
  ST.register_beq r sail_pc_reg = false ->
  ST.register_beq r sail_nextpc_reg = false ->
  ST.register_lookup r (tick_clock_state (interrupt_try_step_state (put_sail_nextpc s dest))) =
  ST.register_lookup r s.
Proof.
  intros Hmtime Hcycle Hevent Hpc Hnext.
  rewrite tick_clock_lookup_other by assumption.
  unfold interrupt_try_step_state.
  rewrite SailPostlude.sail_postlude_dispatch_lookup_other by assumption.
  unfold put_sail_pc, put_sail_nextpc.
  rewrite !register_lookup_set_other by assumption. reflexivity.
Qed.

Theorem scalar_cold_reset_illegal_handler_endpoint_fields
    board mem body info dest trapped th :
  let tval := zext64 (ST.instr_info_instbits info) in
  ST.register_lookup sail_priv_reg body = ST.Machine ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true ->
  Sail.tvec_addr (ST.register_lookup sail_mtvec_reg body)
    (Z_to_bv 64 (exception_code ExcIllegalInstr)) = Some dest ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.handle_exception (Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
      (@Sail.zero_extend' 32 64 (ST.instr_info_instbits info))))
    (body, mem) tt (trapped, mem) th ->
  let final := tick_clock_state (interrupt_try_step_state trapped) in
  ST.register_lookup (ST.R_Privilege ST.cur_privilege) final = ST.Machine /\
  ST.register_lookup sail_mepc_reg final = sail_pc body /\
  ST.register_lookup sail_mcause_reg final = Z_to_bv 64 (exception_code ExcIllegalInstr) /\
  ST.register_lookup sail_mtval_reg final = tval /\
  sail_pc final = dest.
Proof.
  intros tval Hpriv HS Hvec Hhandler final.
  pose proof Hhandler as Hcontext.
  rewrite scalar_illegal_instr_exception_context in Hcontext.
  destruct (sail_scalar_handle_address_exception_machine_slot16_safe_run board mem body PrivM
    (ST.register_lookup (ST.R_bitvector_64 ST.medeleg) body)
    ExcIllegalInstr (ST.E_Illegal_Instr tt) tval dest ScalarIllegalInstr
    Hpriv HS eq_refl eq_refl Hvec) as (expected & Hhandler_expected & _).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hcontext Hhandler_expected)
    as (_ & Hstate & _).
  pose proof (f_equal fst Hstate) as Htrap. cbn [fst] in Htrap.
  unfold final. rewrite Htrap.
  repeat match goal with |- _ /\ _ => split end.
  all: try rewrite scalar_cold_illegal_register_frame by reflexivity.
  - apply sync_write_state_priv.
  - apply sync_write_state_mepc.
  - rewrite sync_write_state_mcause, sync_post_mcause_eq. reflexivity.
  - apply sync_write_state_mtval.
  - unfold sail_pc, interrupt_try_step_state.
    rewrite tick_clock_lookup_other by reflexivity.
    unfold SailPostlude.sail_postlude_dispatch_state.
    rewrite SailPostlude.sail_postlude_dispatch_lookup_other by reflexivity.
    fold sail_pc. rewrite sail_pc_put_pc. apply sail_nextpc_put_nextpc.
Qed.
