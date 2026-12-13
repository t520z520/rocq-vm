From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  PCBridge ClockBridge IrqEquivTrapBoundary.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Lemma lift_register_fragment {B} (fallback : effect_handler_on (ST.regstate * B))
    b A (m : ST.M A) s v s' tr :
  sail_run (with_registers reject_effects) m s v s' tr ->
  sail_run (with_registers_and_bus fallback) m (s, b) v (s', b) tr.
Proof.
  apply (sail_run_embed _ _ (fun sr => (sr, b))).
  intros U oc p a p' H. destruct oc; cbn [with_registers reject_effects] in H;
    try discriminate; inversion H; reflexivity.
Qed.

(* A nonretiring step runs its guest handler and shares the same PC and
   event postlude. These cases may obtain the step from active dispatch
   or from a waiting instruction that faults. *)
Inductive sail_nonretiring_handler : ST.Step -> ST.M unit -> Prop :=
| NonretiringIllegal info :
    sail_nonretiring_handler (ST.Step_Execute (ST.Illegal_Instruction tt, info))
      (Sail.handle_exception
        (Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
          (@Sail.zero_extend' 32 64 (ST.instr_info_instbits info))))
| NonretiringTrap priv context pc info :
    sail_nonretiring_handler (ST.Step_Execute (ST.Trap (priv, context, pc), info))
      (ST.Defs.bind (Sail.transform_exception_context context info) (fun context' =>
        ST.Defs.bind (Sail.exception_handler priv context' pc) Sail.set_next_pc))
| NonretiringFetchFault context :
    sail_nonretiring_handler (ST.Step_Fetch_Failure context) (Sail.handle_exception context).

Theorem sail_try_step_nonretiring_from_handler {B}
    (fallback : effect_handler_on (ST.regstate * B)) step_no exit_wait
    s b s_irq b_irq s_body b_body s_trap b_trap initial step handler ti tb th :
  sail_run (with_registers_and_bus fallback) (Sail.update_mip tt)
    (s, b) tt (s_irq, b_irq) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = initial ->
  sail_nonretiring_handler step handler ->
  sail_run (with_registers_and_bus fallback) (match initial with
     | ST.HART_ACTIVE tt => Sail.run_hart_active step_no
     | ST.HART_WAITING (reason, wait_info) =>
         Sail.run_hart_waiting step_no reason wait_info exit_wait
     end)
    (sample_retirement_state s_irq, b_irq)
    step (s_body, b_body) tb ->
  sail_run (with_registers_and_bus fallback) handler
    (s_body, b_body) tt (s_trap, b_trap) th ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_trap = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_trap = None ->
  exists tr, sail_run (with_registers_and_bus fallback) (Sail.try_step step_no exit_wait)
    (s, b) false (interrupt_try_step_state s_trap, b_trap) tr.
Proof.
  intros Hirq Hinitial Hkind Hbody Hhandler Hafter Hno_trigger.
  set (s_pc := put_sail_pc s_trap (sail_nextpc s_trap)).
  set (s_clear := interrupt_try_step_state s_trap).
  assert (Hno_clear : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_clear = None).
  { unfold s_clear, interrupt_try_step_state, put_sail_pc.
    rewrite SailPostlude.sail_clear_written_event_index_preserves_trigger.
    now rewrite register_lookup_set_other by reflexivity. }
  destruct (SailPostlude.sail_read_reg_runs reject_effects s_irq sail_priv_reg) as [tp Hp].
  destruct (sail_retire_gate_runs reject_effects s_irq (ST.register_lookup sail_priv_reg s_irq))
    as [tg Hg].
  set (s_sample := sample_retirement_state s_irq) in *.
  assert (Hinitial_sample : ST.register_lookup SailPostlude.sail_hart_state_reg s_sample = initial).
  { unfold s_sample. now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (SailPostlude.sail_read_reg_runs reject_effects s_sample SailPostlude.sail_hart_state_reg)
    as [trhs Hhs].
  destruct (SailPostlude.sail_read_reg_runs reject_effects s_trap SailPostlude.sail_hart_state_reg)
    as [trha Hha].
  destruct (sail_tick_pc_runs reject_effects s_trap) as [tpc Hpc].
  destruct (sail_retire_counter_enabled_exact reject_effects false s_pc) as [te He].
  destruct (SailPostlude.sail_dispatch_events_runs reject_effects s_pc) as [td Hdisp].
  destruct (SailPostlude.sail_clear_written_event_index_runs reject_effects s_pc) as [tc Hclear].
  destruct (SailPostlude.sail_update_triggers_disabled_runs reject_effects s_clear Hno_clear)
    as [tu Hu].
  eexists. unfold Sail.try_step, Sail.ext_pre_step_hook; cbn beta iota zeta.
  eapply sail_run_bind.
  { eapply sail_run_bind; [exact Hirq | exact (lift_register_fragment fallback b_irq _ _ _ _ _ _ Hp)]. }
  eapply sail_run_bind; [exact (lift_register_fragment fallback b_irq _ _ _ _ _ _ Hg) |].
  eapply sail_run_bind.
  { eapply sail_run_bind; [|exact (lift_register_fragment fallback b_irq _ _ _ _ _ _ Hhs)].
    econstructor; [reflexivity | constructor]. }
  rewrite Hinitial_sample.
  eapply sail_run_bind; [exact Hbody |].
  destruct Hkind; cbn beta iota zeta.
  all: eapply sail_run_bind;
    [eapply sail_run_bind; [exact Hhandler |
        exact (lift_register_fragment fallback b_trap _ _ _ _ _ _ Hha)] |].
  all: rewrite Hafter.
  all: eapply sail_run_bind; [exact (lift_register_fragment fallback b_trap _ _ _ _ _ _ Hpc) |].
  all: eapply sail_run_bind; [exact (lift_register_fragment fallback b_trap _ _ _ _ _ _ He) |].
  all: cbn beta iota zeta. cbn [Sail.get_config_rvfi].
  all: eapply sail_run_bind; [|constructor].
  all: eapply sail_run_bind; [|constructor].
  all: eapply sail_run_bind; [|exact (lift_register_fragment fallback b_trap _ _ _ _ _ _ Hu)].
  all: eapply sail_run_bind; [|exact (lift_register_fragment fallback b_trap _ _ _ _ _ _ Hclear)].
  all: eapply sail_run_bind; [constructor | exact (lift_register_fragment fallback b_trap _ _ _ _ _ _ Hdisp)].
Qed.


(* Illegal instructions share this non-retiring postlude whether the
   active decoder rejects them or a waiting WFI triggers TW. *)
Theorem sail_try_step_illegal_from_handler {B}
    (fallback : effect_handler_on (ST.regstate * B)) step_no exit_wait
    s b s_irq b_irq s_body b_body s_trap b_trap initial info ti tb th :
  sail_run (with_registers_and_bus fallback) (Sail.update_mip tt)
    (s, b) tt (s_irq, b_irq) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = initial ->
  sail_run (with_registers_and_bus fallback) (match initial with
     | ST.HART_ACTIVE tt => Sail.run_hart_active step_no
     | ST.HART_WAITING (reason, wait_info) =>
         Sail.run_hart_waiting step_no reason wait_info exit_wait
     end)
    (sample_retirement_state s_irq, b_irq)
    (ST.Step_Execute (ST.Illegal_Instruction tt, info)) (s_body, b_body) tb ->
  sail_run (with_registers_and_bus fallback) (Sail.handle_exception
      (Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
        (@Sail.zero_extend' 32 64 (ST.instr_info_instbits info))))
    (s_body, b_body) tt (s_trap, b_trap) th ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_trap = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_trap = None ->
  exists tr, sail_run (with_registers_and_bus fallback) (Sail.try_step step_no exit_wait)
    (s, b) false (interrupt_try_step_state s_trap, b_trap) tr.
Proof.
  intros Hirq Hinitial Hbody Hhandler Hafter Hno_trigger.
  eapply sail_try_step_nonretiring_from_handler;
    [exact Hirq | exact Hinitial | constructor | exact Hbody | exact Hhandler |
      exact Hafter | exact Hno_trigger].
Qed.

Corollary sail_macro_illegal_from_handler {B}
    (fallback : effect_handler_on (ST.regstate * B)) step_no exit_wait
    s b s_irq b_irq s_body b_body s_trap b_trap initial info ti tb th :
  sail_run (with_registers_and_bus fallback) (Sail.update_mip tt)
    (s, b) tt (s_irq, b_irq) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = initial ->
  sail_run (with_registers_and_bus fallback) (match initial with
     | ST.HART_ACTIVE tt => Sail.run_hart_active step_no
     | ST.HART_WAITING (reason, wait_info) =>
         Sail.run_hart_waiting step_no reason wait_info exit_wait
     end)
    (sample_retirement_state s_irq, b_irq)
    (ST.Step_Execute (ST.Illegal_Instruction tt, info)) (s_body, b_body) tb ->
  sail_run (with_registers_and_bus fallback) (Sail.handle_exception
      (Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
        (@Sail.zero_extend' 32 64 (ST.instr_info_instbits info))))
    (s_body, b_body) tt (s_trap, b_trap) th ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_trap = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_trap = None ->
  exists tr, sail_macro_step (with_registers_and_bus fallback) step_no exit_wait (fun _ => true)
    s b false (tick_clock_state (interrupt_try_step_state s_trap)) b_trap tr.
Proof.
  intros Hirq Hinitial Hbody Hhandler Hafter Hno_trigger.
  destruct (sail_try_step_illegal_from_handler fallback step_no exit_wait
    s b s_irq b_irq s_body b_body s_trap b_trap initial info ti tb th
    Hirq Hinitial Hbody Hhandler Hafter Hno_trigger) as [tr Hstep].
  destruct (sail_tick_clock_exact reject_effects (interrupt_try_step_state s_trap))
    as [tc Hclock].
  exists (tr ++ (tc ++ nil))%list. unfold sail_macro_step, sail_macro_program.
  eapply sail_run_bind; [exact Hstep |].
  cbn beta iota. eapply sail_run_bind.
  - exact (lift_register_fragment fallback b_trap _ _ _ _ _ _ Hclock).
  - constructor.
Qed.
