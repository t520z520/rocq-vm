(** * Synchronous traps take the nonretiring Sail postlude *)
From Stdlib Require Import List.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  PCBridge ClockBridge IrqEquivTrapBoundary EcallEbreakEquiv_TrapDispatch
  SailScalarPhysicalBus ScalarAccessRetiredMacro ScalarAccessMacroObservation BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.

Local Lemma scalar_trap_handler_bind {B} (fallback : effect_handler_on (ST.regstate * B))
    priv ctx pc info s0 b0 ctx' s1 b1 dest s2 b2 s3 b3 tr_ctx tr_handler tr_pc :
  sail_run (with_registers_and_bus fallback)
    (Sail.transform_exception_context ctx info) (s0, b0) ctx' (s1, b1) tr_ctx ->
  sail_run (with_registers_and_bus fallback) (Sail.exception_handler priv ctx' pc)
    (s1, b1) dest (s2, b2) tr_handler ->
  sail_run (with_registers_and_bus fallback) (Sail.set_next_pc dest)
    (s2, b2) tt (s3, b3) tr_pc ->
  sail_run (with_registers_and_bus fallback)
    (ST.Defs.bind (Sail.transform_exception_context ctx info) (fun ctx'' =>
      ST.Defs.bind (Sail.exception_handler priv ctx'' pc) Sail.set_next_pc))
    (s0, b0) tt (s3, b3) (tr_ctx ++ tr_handler ++ tr_pc).
Proof.
  intros Hctx Hhandler Hpc. eapply sail_run_bind; [exact Hctx|].
  eapply sail_run_bind; [exact Hhandler|exact Hpc].
Qed.

(** Feed an actual generated synchronous trap through the complete
    `try_step` and clock postlude. The three handler runs are explicit so a
    caller can reuse generated context transformation, delegation, and
    next-PC evidence independently. *)
Theorem sail_macro_active_synchronous_trap_from_runs {B}
    (fallback : effect_handler_on (ST.regstate * B)) step_no exit_wait
    s b s_irq b_irq s_body b_body s_ctx b_ctx s_handler b_handler s_trap b_trap
    priv ctx pc info ctx' dest ti tb tctx th tpc :
  sail_run (with_registers_and_bus fallback) (Sail.update_mip tt)
    (s, b) tt (s_irq, b_irq) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run (with_registers_and_bus fallback) (Sail.run_hart_active step_no)
    (sample_retirement_state s_irq, b_irq)
    (ST.Step_Execute (ST.Trap (priv, ctx, pc), info)) (s_body, b_body) tb ->
  sail_run (with_registers_and_bus fallback) (Sail.transform_exception_context ctx info)
    (s_body, b_body) ctx' (s_ctx, b_ctx) tctx ->
  sail_run (with_registers_and_bus fallback) (Sail.exception_handler priv ctx' pc)
    (s_ctx, b_ctx) dest (s_handler, b_handler) th ->
  sail_run (with_registers_and_bus fallback) (Sail.set_next_pc dest)
    (s_handler, b_handler) tt (s_trap, b_trap) tpc ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_trap = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_trap = None ->
  exists tr,
    sail_macro_step (with_registers_and_bus fallback) step_no exit_wait (fun _ => true)
      s b false (tick_clock_state (interrupt_try_step_state s_trap)) b_trap tr /\
    sail_pc (tick_clock_state (interrupt_try_step_state s_trap)) = sail_nextpc s_trap /\
    ST.register_lookup sail_minstret_reg
      (tick_clock_state (interrupt_try_step_state s_trap)) =
      ST.register_lookup sail_minstret_reg s_trap.
Proof.
  intros Hirq Hactive Hbody Hctx Hhandler Hpc Hafter Hno_trigger.
  pose proof (scalar_trap_handler_bind fallback priv ctx pc info
    s_body b_body ctx' s_ctx b_ctx dest s_handler b_handler s_trap b_trap
    tctx th tpc Hctx Hhandler Hpc) as Hcombined.
  destruct (sail_macro_active_trap_from_handler fallback step_no exit_wait
    s b s_irq b_irq s_body b_body s_trap b_trap priv ctx pc info ti tb
    (tctx ++ th ++ tpc) Hirq Hactive Hbody Hcombined Hafter Hno_trigger)
    as [tr Hmacro].
  exists tr. split; [exact Hmacro|]. split.
  - unfold sail_pc, interrupt_try_step_state.
    rewrite tick_clock_lookup_other by reflexivity.
    unfold SailPostlude.sail_postlude_dispatch_state.
    rewrite SailPostlude.sail_postlude_dispatch_lookup_other by reflexivity.
    apply sail_pc_put_pc.
  - apply IrqEquivTrapBoundary.interrupt_tick_minstret.
Qed.

Theorem scalar_trap_macro_observed_from_runs bcfg step_no exit_wait
    s mem s_irq mem_irq s_body mem_body s_ctx mem_ctx s_handler mem_handler s_trap mem_trap
    priv ctx pc info ctx' dest t_irq t_body t_ctx t_handler t_pc :
  sail_run (sail_scalar_physical_effects bcfg) (Sail.update_mip tt)
    (s, mem) tt (s_irq, mem_irq) t_irq ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run (sail_scalar_physical_effects bcfg) (Sail.run_hart_active step_no)
    (sample_retirement_state s_irq, mem_irq)
    (ST.Step_Execute (ST.Trap (priv, ctx, pc), info)) (s_body, mem_body) t_body ->
  sail_run (sail_scalar_physical_effects bcfg) (Sail.transform_exception_context ctx info)
    (s_body, mem_body) ctx' (s_ctx, mem_ctx) t_ctx ->
  sail_run (sail_scalar_physical_effects bcfg) (Sail.exception_handler priv ctx' pc)
    (s_ctx, mem_ctx) dest (s_handler, mem_handler) t_handler ->
  sail_run (sail_scalar_physical_effects bcfg) (Sail.set_next_pc dest)
    (s_handler, mem_handler) tt (s_trap, mem_trap) t_pc ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_trap = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_trap = None ->
  exists tr,
    sail_macro_step (sail_scalar_physical_effects bcfg) step_no exit_wait (fun _ => true)
      s mem false (tick_clock_state (interrupt_try_step_state s_trap)) mem_trap tr /\
    sail_pc (tick_clock_state (interrupt_try_step_state s_trap)) = sail_nextpc s_trap /\
    ST.register_lookup sail_minstret_reg
      (tick_clock_state (interrupt_try_step_state s_trap)) =
      ST.register_lookup sail_minstret_reg s_trap /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects bcfg)
      step_no exit_wait s mem false tr (sail_exception_outcome ctx).
Proof.
  intros Hirq Hactive Hbody Hctx Hhandler Hpc Hafter Hno_trigger.
  assert (Hirq' : sail_run (with_registers_and_bus (sail_scalar_physical_effects bcfg))
      (Sail.update_mip tt) (s, mem) tt (s_irq, mem_irq) t_irq)
    by (apply ScalarAccessRetiredMacro.scalar_run_register_handler; exact Hirq).
  assert (Hbody' : sail_run (with_registers_and_bus (sail_scalar_physical_effects bcfg))
      (Sail.run_hart_active step_no) (sample_retirement_state s_irq, mem_irq)
      (ST.Step_Execute (ST.Trap (priv, ctx, pc), info)) (s_body, mem_body) t_body)
    by (apply ScalarAccessRetiredMacro.scalar_run_register_handler; exact Hbody).
  assert (Hctx' : sail_run (with_registers_and_bus (sail_scalar_physical_effects bcfg))
      (Sail.transform_exception_context ctx info) (s_body, mem_body) ctx'
      (s_ctx, mem_ctx) t_ctx)
    by (apply ScalarAccessRetiredMacro.scalar_run_register_handler; exact Hctx).
  assert (Hhandler' : sail_run (with_registers_and_bus (sail_scalar_physical_effects bcfg))
      (Sail.exception_handler priv ctx' pc) (s_ctx, mem_ctx) dest
      (s_handler, mem_handler) t_handler)
    by (apply ScalarAccessRetiredMacro.scalar_run_register_handler; exact Hhandler).
  assert (Hpc' : sail_run (with_registers_and_bus (sail_scalar_physical_effects bcfg))
      (Sail.set_next_pc dest) (s_handler, mem_handler) tt (s_trap, mem_trap) t_pc)
    by (apply ScalarAccessRetiredMacro.scalar_run_register_handler; exact Hpc).
  destruct (sail_macro_active_synchronous_trap_from_runs
    (sail_scalar_physical_effects bcfg) step_no exit_wait
    s mem s_irq mem_irq s_body mem_body s_ctx mem_ctx s_handler mem_handler
    s_trap mem_trap priv ctx pc info ctx' dest t_irq t_body t_ctx t_handler t_pc
    Hirq' Hactive Hbody' Hctx' Hhandler' Hpc' Hafter Hno_trigger)
    as (tr & Hmacro & Hpc_final & Hminstret).
  assert (Hmacro_board : sail_macro_step (sail_scalar_physical_effects bcfg)
      step_no exit_wait (fun _ => true) s mem false
      (tick_clock_state (interrupt_try_step_state s_trap)) mem_trap tr).
  { unfold sail_macro_step in *. now apply ScalarAccessRetiredMacro.scalar_run_register_handler. }
  assert (Hlabel : sail_macro_observes_hart_outcome (sail_scalar_physical_effects bcfg)
      step_no exit_wait s mem false tr (sail_exception_outcome ctx)).
  { eapply sail_scalar_macro_observes_active; try eassumption. reflexivity. }
  exists tr. repeat split; assumption.
Qed.

(** The architectural context is unchanged when H is disabled. Setting the
    target PC after the handler is a single generated nextPC write. *)
Theorem scalar_trap_macro_from_exception_handler bcfg step_no exit_wait
    s mem s_irq mem_irq s_body mem_body s_handler priv ctx pc info dest ti tb th :
  let handle := sail_scalar_physical_effects bcfg in
  let s_trap := put_sail_nextpc s_handler dest in
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem_irq) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.run_hart_active step_no) (sample_retirement_state s_irq, mem_irq)
    (ST.Step_Execute (ST.Trap (priv, ctx, pc), info)) (s_body, mem_body) tb ->
  sail_run handle (Sail.exception_handler priv ctx pc) (s_body, mem_body) dest
    (s_handler, mem_body) th ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_handler = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_handler = None ->
  exists tr,
    sail_macro_step handle step_no exit_wait (fun _ => true)
      s mem false (tick_clock_state (interrupt_try_step_state s_trap)) mem_body tr /\
    sail_pc (tick_clock_state (interrupt_try_step_state s_trap)) = dest /\
    ST.register_lookup sail_minstret_reg
      (tick_clock_state (interrupt_try_step_state s_trap)) =
      ST.register_lookup sail_minstret_reg s_handler /\
    sail_macro_observes_hart_outcome handle step_no exit_wait s mem false tr
      (sail_exception_outcome ctx).
Proof.
  intros handle s_trap Hirq Hactive Hbody Hhandler Hafter Hno_trigger.
  assert (Hctx : sail_run handle (Sail.transform_exception_context ctx info)
      (s_body, mem_body) ctx (s_body, mem_body) []).
  { rewrite transform_exception_context_no_h. constructor. }
  assert (Hafter' : ST.register_lookup SailPostlude.sail_hart_state_reg s_trap = ST.HART_ACTIVE tt).
  { unfold s_trap, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Htrigger' : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_trap = None).
  { unfold s_trap, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hpc : exists tpc, sail_run handle (Sail.set_next_pc dest)
      (s_handler, mem_body) tt (s_trap, mem_body) tpc).
  { eexists. eapply SailRunNext; [reflexivity | constructor]. }
  destruct Hpc as [tpc Hpc].
  destruct (scalar_trap_macro_observed_from_runs bcfg step_no exit_wait
    s mem s_irq mem_irq s_body mem_body s_body mem_body s_handler mem_body s_trap mem_body
    priv ctx pc info ctx dest ti tb [] th tpc Hirq Hactive Hbody Hctx Hhandler Hpc Hafter' Htrigger')
    as (tr & Hmacro & Hnext & Hinstret & Houtcome).
  unfold s_trap in Hnext. rewrite sail_nextpc_put_nextpc in Hnext.
  unfold s_trap, put_sail_nextpc in Hinstret.
  rewrite register_lookup_set_other in Hinstret by reflexivity.
  exists tr. repeat split; assumption.
Qed.

Lemma scalar_trap_macro_lookup_other r s_handler dest :
  ST.register_beq r sail_mcycle_reg = false ->
  ST.register_beq r sail_mtime_reg = false ->
  ST.register_beq r SailPostlude.sail_written_event_index_reg = false ->
  ST.register_beq r sail_pc_reg = false ->
  ST.register_beq r sail_nextpc_reg = false ->
  ST.register_lookup r (tick_clock_state
    (interrupt_try_step_state (put_sail_nextpc s_handler dest))) =
  ST.register_lookup r s_handler.
Proof.
  intros Hcy Htime Hev Hpc Hnext. unfold interrupt_try_step_state.
  rewrite tick_clock_lookup_other by assumption.
  rewrite SailPostlude.sail_postlude_dispatch_lookup_other by exact Hev.
  unfold put_sail_pc, put_sail_nextpc. now rewrite !register_lookup_set_other.
Qed.
