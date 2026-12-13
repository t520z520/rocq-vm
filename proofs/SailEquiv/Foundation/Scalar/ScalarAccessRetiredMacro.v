(** * Retirement and clock after a successful scalar-board instruction *)
From Stdlib Require Import List ZArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailScalarPhysicalBus
  ClockBridge TryStepSuccess.
From RocqVMProofs.SailEquiv Require SailPostlude.

Local Lemma scalar_register_handler_redundant cfg T (oc : SI.outcome (fun _ => ST.exception) T) st :
  with_registers_and_bus (sail_scalar_physical_effects cfg) T oc st =
  sail_scalar_physical_effects cfg T oc st.
Proof. destruct oc; destruct st; reflexivity. Qed.

Local Lemma scalar_run_register_handler cfg A (program : ST.M A) st value final trace :
  sail_run (sail_scalar_physical_effects cfg) program st value final trace <->
  sail_run (with_registers_and_bus (sail_scalar_physical_effects cfg)) program st value final trace.
Proof.
  split.
  - apply (sail_run_embed _ _ (fun x => x)).
    intros T oc sr v sr' H. now rewrite scalar_register_handler_redundant.
  - apply (sail_run_embed _ _ (fun x => x)).
    intros T oc sr v sr' H. now rewrite scalar_register_handler_redundant in H.
Qed.

Theorem sail_scalar_macro_retired_from_active cfg step_no exit_wait s mem s_irq s_body body_mem
    info ti tb :
  sail_run (sail_scalar_physical_effects cfg) (Sail.update_mip tt)
    (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run (sail_scalar_physical_effects cfg) (Sail.run_hart_active step_no)
    (sample_retirement_state s_irq, mem)
    (ST.Step_Execute (ST.Retire_Success tt, info)) (s_body, body_mem) tb ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None ->
  exists trace, sail_macro_step (sail_scalar_physical_effects cfg)
    step_no exit_wait (fun _ => true) s mem false
    (tick_clock_state (successful_try_step_state s_body)) body_mem trace.
Proof.
  intros Hirq Hactive Hbody Hafter Hno_trigger.
  apply scalar_run_register_handler in Hirq, Hbody.
  destruct (sail_macro_success_from_active (sail_scalar_physical_effects cfg)
    step_no exit_wait s mem s_irq mem s_body body_mem info ti tb
    Hirq Hactive Hbody Hafter Hno_trigger) as [trace Hrun].
  exists trace. unfold sail_macro_step in *. now apply scalar_run_register_handler.
Qed.
