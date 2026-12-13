(** * A successful active MRET keeps its target privilege through the round *)
From Stdlib Require Import List.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailMacro
  SailScalarPhysicalBus ClockBridge PCBridge TryStepSuccess ScalarAccessRetiredMacro.
From RocqVMProofs.SailEquiv Require SailPostlude.

Lemma sail_successful_macro_postlude_preserves_privilege s :
  ST.register_lookup sail_priv_reg (tick_clock_state (successful_try_step_state s)) =
  ST.register_lookup sail_priv_reg s.
Proof.
  change (ST.register_lookup sail_priv_reg
    (SailPostlude.account_dispatch_state true (put_sail_pc s (sail_nextpc s))) =
    ST.register_lookup sail_priv_reg s).
  rewrite SailPostlude.account_dispatch_state_lookup_other by reflexivity.
  unfold put_sail_pc. apply register_lookup_set_other. reflexivity.
Qed.

Theorem sail_scalar_successful_macro_reaches_body_privilege cfg step_no exit_wait
    s mem s_irq s_body body_mem info ti tb waiting final final_mem trace :
  sail_run (sail_scalar_physical_effects cfg) (Sail.update_mip tt)
    (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run (sail_scalar_physical_effects cfg) (Sail.run_hart_active step_no)
    (sample_retirement_state s_irq, mem)
    (ST.Step_Execute (ST.Retire_Success tt, info)) (s_body, body_mem) tb ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None ->
  sail_macro_step (sail_scalar_physical_effects cfg) step_no exit_wait (fun _ => true)
    s mem waiting final final_mem trace ->
  waiting = false /\ final_mem = body_mem /\
  ST.register_lookup sail_priv_reg final = ST.register_lookup sail_priv_reg s_body.
Proof.
  intros Hupdate Hactive_irq Hbody Hafter Hno_trigger Hrun.
  destruct (sail_scalar_macro_retired_from_active cfg step_no exit_wait
    s mem s_irq s_body body_mem info ti tb Hupdate Hactive_irq Hbody Hafter Hno_trigger)
    as (expected & Hexpected).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hexpected)
    as (-> & -> & -> & _).
  repeat split. apply sail_successful_macro_postlude_preserves_privilege.
Qed.
