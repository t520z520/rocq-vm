(** * Observing an actual rejected PMP CSR active phase on the exact board *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule ClockBridge PCBridge CsrComposition
  ActiveOpImm ScalarAccessPrivPmpDenied MachineRegisterEquiv
  ScalarAccessBoardExactPmaObservedPrivPmpFault
  ScalarAccessExactBoardPmpCsrObservedPhases.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem scalar_exact_board_privilege_denied_pmp_active_phase_supplies_observation i s mem
    s_irq body body_mem pm target operand rd immediate op reentrant ti tb :
  let board := sail_rva20s64_board_config 0x80000000 in
  let effects := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state s_irq in
  let raw := scalar_priv_pmp_word target operand rd immediate op in
  let instruction := scalar_priv_pmp_insn target operand rd immediate op in
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  scalar_priv_pmp_denied target pm ->
  ST.register_lookup sail_priv_reg s = sail_privilege_of pm ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run effects (Sail.run_hart_active (input_step_no i)) (sampled, mem)
    (ST.Step_Execute (ST.Illegal_Instruction tt,
      active_base_instruction_info sampled raw instruction reentrant)) (body, body_mem) tb ->
  scalar_exact_board_observed_illegal_priv_pmp_input i s mem.
Proof.
  intros board effects sampled raw instruction Hexit Htick [Hnotm Htarget] Hpriv Hinitial Hupdate Hactive Hbody.
  unfold scalar_exact_board_observed_illegal_priv_pmp_input.
  split; [exact Hexit|]. split; [exact Htick|].
  intros waiting final final_mem trace Hrun.
  rewrite Hinitial.
  exists (active_base_instruction_info sampled raw instruction reentrant), target, operand, rd, immediate, op.
  split.
  - eapply ScalarAccessExactBoardPmpCsrObservedPhases.scalar_csr_active_phase_is_actual_observation;
      eassumption.
  - split; [reflexivity|]. split.
    + change (@Sail.zero_extend' 32 32 raw = raw).
      apply bv_eq. unfold Sail.zero_extend', Operators_mwords.zero_extend.
      cbn. apply bv_wrap_small, bv_unsigned_in_range.
    + split; [|exact Htarget].
      change (ST.register_lookup sail_priv_reg s <> ST.Machine).
      rewrite Hpriv. destruct pm; [discriminate|discriminate|contradiction].
Qed.
