(** * Identify the actual macro endpoint of a successful active instruction *)
From Stdlib Require Import List ZArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SailScalarPhysicalBus
  SailPostlude TryStepSuccess ClockBridge ScalarAccessRetiredMacro ScalarAccessMacroObservation.
From RocqVM.ISA Require Import Hart.

Theorem sail_scalar_retired_macro_inversion cfg step_no exit_wait
    s mem s_irq s_body body_mem final final_mem waiting info ti tb trace :
  let handle := sail_scalar_physical_effects cfg in
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  ST.register_lookup sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.run_hart_active step_no)
    (sample_retirement_state s_irq, mem)
    (ST.Step_Execute (ST.Retire_Success tt, info)) (s_body, body_mem) tb ->
  ST.register_lookup sail_hart_state_reg s_body = ST.HART_ACTIVE tt ->
  ST.register_lookup sail_written_trigger_index_reg s_body = None ->
  sail_macro_step handle step_no exit_wait (fun _ => true)
    s mem waiting final final_mem trace ->
  waiting = false /\
  final = tick_clock_state (successful_try_step_state s_body) /\
  final_mem = body_mem /\
  sail_macro_observes_hart_outcome handle step_no exit_wait s mem waiting trace HRetired.
Proof.
  intros handle Hirq Hinitial Hactive Hbody Hafter Hno_trigger Hmacro.
  destruct (sail_scalar_macro_retired_from_active cfg step_no exit_wait s mem s_irq
    s_body body_mem info ti tb Hirq Hactive Hbody Hafter Hno_trigger) as [canonical Hcanonical].
  pose proof Hmacro as Hactual.
  unfold sail_macro_step in Hactual, Hcanonical.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hcanonical)
    as (Hwaiting & Hendpoint & _).
  injection Hendpoint as Hfinal Hmemory.
  split; [exact Hwaiting|]. split; [exact Hfinal|]. split; [exact Hmemory|].
  eapply sail_scalar_macro_observes_active; [exact Hirq|exact Hactive|exact Hbody|exact Hmacro|].
  change (sail_architectural_outcome (ST.register_lookup sail_hart_state_reg s)
    (ST.Step_Execute (ST.Retire_Success tt, info)) = Some HRetired).
  now rewrite Hinitial.
Qed.
