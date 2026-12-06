(** * The checked fetch-failure path through the generated step and clock *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailScalarPhysicalBus ClockBridge BoundaryOutcomeAgreement
  IrqEquivTrapBoundary TryStepIllegal ScalarAccessMacroObservation
  ScalarAccessRetiredMacro ScalarAccessPmaRangeComposition.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_scalar_fetch_trap_macro_from_handler board step_no exit_wait
    s mem s_irq s_body s_trap context ti tb th outcome :
  let handle := sail_scalar_physical_effects board in
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.run_hart_active step_no) (sample_retirement_state s_irq, mem)
    (ST.Step_Fetch_Failure context) (s_body, mem) tb ->
  sail_run handle (Sail.handle_exception context) (s_body, mem) tt (s_trap, mem) th ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_trap = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_trap = None ->
  sail_exception_outcome context = outcome ->
  exists trace,
    sail_macro_step handle step_no exit_wait (fun _ => true) s mem false
      (tick_clock_state (interrupt_try_step_state s_trap)) mem trace /\
    sail_macro_observes_hart_outcome handle step_no exit_wait s mem false trace outcome /\
    ST.register_lookup sail_minstret_reg (tick_clock_state (interrupt_try_step_state s_trap)) =
      ST.register_lookup sail_minstret_reg s_trap.
Proof.
  intros handle Hirq Hactive Hbody Hhandler Hafter Hno_trigger Hout.
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hirq)
    as Hirq_wrapped.
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hbody)
    as Hbody_wrapped.
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hhandler)
    as Hhandler_wrapped.
  destruct (sail_try_step_nonretiring_from_handler handle step_no exit_wait
    s mem s_irq mem s_body mem s_trap mem (ST.HART_ACTIVE tt)
    (ST.Step_Fetch_Failure context) (Sail.handle_exception context) ti tb th
    Hirq_wrapped Hactive (NonretiringFetchFault context) Hbody_wrapped Hhandler_wrapped Hafter Hno_trigger)
    as (t_step & Hstep_wrapped).
  pose proof (proj2 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hstep_wrapped)
    as Hstep.
  destruct (sail_tick_clock_exact reject_effects (interrupt_try_step_state s_trap))
    as (t_clock & Hclock).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hclock) as Hclock_board.
  assert (Hmacro : sail_macro_step handle step_no exit_wait (fun _ => true) s mem false
    (tick_clock_state (interrupt_try_step_state s_trap)) mem (t_step ++ (t_clock ++ []))).
  { unfold sail_macro_step, sail_macro_program.
    eapply sail_run_bind; [exact Hstep|].
    cbn beta iota. eapply sail_run_bind; [exact Hclock_board|constructor]. }
  exists (t_step ++ (t_clock ++ [])). split; [exact Hmacro|]. split.
  - eapply sail_scalar_macro_observes_active; try eassumption. cbn. now rewrite Hout.
  - apply interrupt_tick_minstret.
Qed.
