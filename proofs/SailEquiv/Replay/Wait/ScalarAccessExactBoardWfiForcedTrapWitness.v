(** * Derive a forced Supervisor WFI trap run from the waiting state *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro MacroSchedule
  ClockBridge SailScalarPhysicalBus SailIrqUpdate IrqEquivTimerProfile IrqEquivUpdateFull TrapEquivEntry TrapEquivSupervisor
  WfiEquivWake ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessExactBoardWfiWakeWitness ScalarAccessWfiForcedTrapSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem scalar_exact_board_wfi_forced_supervisor_trap_from_state i s mem info dest :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let cause := exception_code ExcIllegalInstr in
  let vector :=
    if bv_bit (ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s) (Z.to_N cause)
    then ST.register_lookup sail_stvec_reg s else ST.register_lookup sail_mtvec_reg s in
  input_exit_wait i = true ->
  input_tick i = (fun _ => true) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_WAITING (ST.WAIT_WFI, info) ->
  ST.register_lookup sail_priv_reg s = ST.Supervisor ->
  @eq_vec 1 (Sail._get_Mstatus_TW (ST.register_lookup sail_mstatus_reg_wake s)) ('b"1") = true ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None ->
  Sail.tvec_addr vector (Z_to_bv 64 cause) = Some dest ->
  neq_vec (and_vec (sail_mip_with_signals sampled) (ST.register_lookup r_mie s))
    sail_zero64 = false ->
  (exists final trace,
    sail_macro_step (sail_scalar_physical_effects board) (input_step_no i) (input_exit_wait i)
      (input_tick i) s mem false final mem trace /\
    Forall scalar_pmp_slot16_event_safe trace) /\
  scalar_pmp_slot16_round_safe 0x80000000 i s mem.
Proof.
  intros board sampled cause vector Hexit Htick HS Hwaiting Hpriv HTW Htrigger Hvector Hpending.
  destruct (sail_scalar_wfi_wake_decision_run board s mem false HS Hpending)
    as (ti & tw & Hupdate & Hwake).
  exact (sail_scalar_wfi_forced_supervisor_trap_certified 0x80000000
    i s mem (sail_mip_before_callback s) info ti tw dest
    Hexit Htick HS Hwaiting Hpriv HTW Htrigger Hvector Hupdate Hwake).
Qed.
