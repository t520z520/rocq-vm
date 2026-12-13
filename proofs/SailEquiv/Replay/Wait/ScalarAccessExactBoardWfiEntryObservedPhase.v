(** * Existing exact WFI-entry observation from actual Sail phases *)
From Stdlib Require Import ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailScalarPhysicalBus MacroSchedule ClockBridge ActiveOpImm IrqEquivTimerProfile
  WfiEquiv_ActiveBody ScalarAccessBoardExactPmaObservedWfiEntry
  ScalarAccessUpdateMipRegisterFrame ScalarAccessExactBoardPmpCsrObservedPhases.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_wfi_entry_input_from_actual_phases
    i s mem s_irq s_body body_mem reentrant ti tb :
  let sampled := sample_retirement_state s_irq in
  let info := active_base_instruction_info sampled wfi_base_word (ST.WFI tt) reentrant in
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  sail_run handle (Sail.run_hart_active (input_step_no i)) (sampled, mem)
    (ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI, info)) (s_body, body_mem) tb ->
  scalar_exact_board_observed_wfi_entry_input i s mem.
Proof.
  intros sampled info Hexit Htick HS Hactive Hupdate Hbody.
  assert (Hactive_irq : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt).
  { rewrite <- (sample_retirement_lookup_other SailPostlude.sail_hart_state_reg s_irq eq_refl).
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      SailPostlude.sail_hart_state_reg HS eq_refl eq_refl Hupdate).
    exact Hactive. }
  split; [exact Hexit|]. split; [exact Htick|].
  intros waiting final final_mem trace Hrun.
  exists info. split.
  - change (sail_macro_observation handle (input_step_no i) (input_exit_wait i)
      (ST.register_lookup SailPostlude.sail_hart_state_reg s) s mem waiting trace
      (observe_sail_macro_outcome (ST.register_lookup SailPostlude.sail_hart_state_reg s)
        (input_exit_wait i) waiting (ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI, info)))).
    rewrite Hactive.
    exact (ScalarAccessExactBoardPmpCsrObservedPhases.scalar_csr_active_phase_is_actual_observation
      board i s mem s_irq s_body body_mem (ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI, info))
      waiting final final_mem ti tb trace Hactive Hupdate Hactive_irq Hbody Hrun).
  - unfold info, active_base_instruction_info, wfi_base_word. vm_compute. reflexivity.
Qed.
