From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailEarlyReturn PCBridge ClockBridge.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Definition interrupt_try_step_state s :=
  SailPostlude.sail_postlude_dispatch_state (put_sail_pc s (sail_nextpc s)).

Local Lemma lift_register_fragment {B} (fallback : effect_handler_on (ST.regstate * B))
    b A (m : ST.M A) s v s' tr :
  sail_run (with_registers reject_effects) m s v s' tr ->
  sail_run (with_registers_and_bus fallback) m (s, b) v (s', b) tr.
Proof.
  apply (sail_run_embed _ _ (fun sr => (sr, b))).
  intros U oc p a p' H. destruct oc; cbn [with_registers reject_effects] in H;
    try discriminate; inversion H; reflexivity.
Qed.

Lemma interrupt_tick_minstret s :
  ST.register_lookup sail_minstret_reg (tick_clock_state (interrupt_try_step_state s)) =
  ST.register_lookup sail_minstret_reg s.
Proof.
  rewrite tick_clock_preserves_minstret. unfold interrupt_try_step_state, put_sail_pc.
  now rewrite SailPostlude.sail_postlude_dispatch_lookup_other, register_lookup_set_other
    by reflexivity.
Qed.

Lemma interrupt_tick_mtime s :
  ST.register_lookup sail_mtime_reg (tick_clock_state (interrupt_try_step_state s)) =
  bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  rewrite tick_clock_mtime. unfold interrupt_try_step_state, put_sail_pc.
  now rewrite SailPostlude.sail_postlude_dispatch_lookup_other, register_lookup_set_other
    by reflexivity.
Qed.

Local Lemma catch_lift_run {S A} (handle : effect_handler_on S) (m : ST.M A)
    s v s' tr :
  (forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None) ->
  sail_run handle m s v s' tr ->
  sail_run handle (ST.Defs.catch_early_return (ST.Defs.liftR m)) s v s' tr.
Proof.
  intros Hextra Hrun.
  induction Hrun as [|T oc k st value st1 r st2 trace Hhandle Hnext IH].
  - constructor.
  - destruct oc; try solve [rewrite Hextra in Hhandle; discriminate].
    all: cbn [ST.Defs.catch_early_return ST.Defs.liftR ST.Defs.try_catch
      ST.Defs.bind ST.Interface.iMon_bind].
    all: econstructor; [exact Hhandle | exact IH].
Qed.

Lemma machine_trap_mdt_disabled :
  Sail.machine_trap_set_mdt tt = ST.returnM tt.
Proof. reflexivity. Qed.

Lemma sail_machine_trap_handler_from_inner s cause pc dest s' tr :
  sail_run (with_registers reject_effects) (Sail.trap_handler_inner ST.Machine cause pc)
    s dest s' tr ->
  sail_run (with_registers reject_effects) (Sail.trap_handler ST.Machine cause pc)
    s dest s' tr.
Proof.
  intro Hinner. unfold Sail.trap_handler. cbn beta iota zeta.
  rewrite machine_trap_mdt_disabled, mr_lift_return, mr_seq_return.
  apply catch_lift_run; [intros; reflexivity | exact Hinner].
Qed.

Theorem sail_handle_machine_interrupt_from_inner s intr dest s' ti :
  sail_run (with_registers reject_effects)
    (Sail.trap_handler_inner ST.Machine (ST.Interrupt intr) (sail_pc s))
    s dest s' ti ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.handle_interrupt intr ST.Machine) s tt (put_sail_nextpc s' dest) tr.
Proof.
  intro Hinner.
  destruct (SailPostlude.sail_read_reg_runs reject_effects s sail_pc_reg) as [tp Hp].
  unfold Sail.handle_interrupt.
  eexists. eapply sail_run_bind; [exact Hp |].
  eapply sail_run_bind.
  - exact (sail_machine_trap_handler_from_inner s (ST.Interrupt intr)
      (sail_pc s) dest s' ti Hinner).
  - econstructor; [reflexivity | constructor].
Qed.

(* A real pending-interrupt result bypasses instruction execution. The
   only trap-specific premise is the actual generated handler run; the
   surrounding reads, PC commit and retired-false postlude are constructed. *)
Theorem sail_try_step_interrupt_from_handler {B}
    (fallback : effect_handler_on (ST.regstate * B)) step_no exit_wait
    s b s_irq b_irq s_body b_body s_trap b_trap intr priv ti tb th :
  sail_run (with_registers_and_bus fallback) (Sail.update_mip tt)
    (s, b) tt (s_irq, b_irq) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run (with_registers_and_bus fallback) (Sail.run_hart_active step_no)
    (sample_retirement_state s_irq, b_irq)
    (ST.Step_Pending_Interrupt (intr, priv)) (s_body, b_body) tb ->
  sail_run (with_registers_and_bus fallback) (Sail.handle_interrupt intr priv)
    (s_body, b_body) tt (s_trap, b_trap) th ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_trap = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_trap = None ->
  exists tr, sail_run (with_registers_and_bus fallback) (Sail.try_step step_no exit_wait)
    (s, b) false (interrupt_try_step_state s_trap, b_trap) tr.
Proof.
  intros Hirq Hactive Hbody Hhandler Hafter Hno_trigger.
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
  assert (Hactive_sample : ST.register_lookup SailPostlude.sail_hart_state_reg s_sample =
    ST.HART_ACTIVE tt).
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
  rewrite Hactive_sample.
  eapply sail_run_bind; [exact Hbody |].
  cbn beta iota zeta. cbn [Sail.get_config_print_instr].
  eapply sail_run_bind.
  { eapply sail_run_bind; [|exact (lift_register_fragment fallback b_trap _ _ _ _ _ _ Hha)].
    eapply sail_run_bind; [constructor | exact Hhandler]. }
  rewrite Hafter.
  eapply sail_run_bind; [exact (lift_register_fragment fallback b_trap _ _ _ _ _ _ Hpc) |].
  eapply sail_run_bind; [exact (lift_register_fragment fallback b_trap _ _ _ _ _ _ He) |].
  cbn beta iota zeta. cbn [Sail.get_config_rvfi].
  eapply sail_run_bind; [|constructor].
  eapply sail_run_bind; [|constructor].
  eapply sail_run_bind; [|exact (lift_register_fragment fallback b_trap _ _ _ _ _ _ Hu)].
  eapply sail_run_bind; [|exact (lift_register_fragment fallback b_trap _ _ _ _ _ _ Hclear)].
  eapply sail_run_bind; [constructor | exact (lift_register_fragment fallback b_trap _ _ _ _ _ _ Hdisp)].
Qed.

Corollary sail_macro_interrupt_from_handler {B}
    (fallback : effect_handler_on (ST.regstate * B)) step_no exit_wait
    s b s_irq b_irq s_body b_body s_trap b_trap intr priv ti tb th :
  sail_run (with_registers_and_bus fallback) (Sail.update_mip tt)
    (s, b) tt (s_irq, b_irq) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run (with_registers_and_bus fallback) (Sail.run_hart_active step_no)
    (sample_retirement_state s_irq, b_irq)
    (ST.Step_Pending_Interrupt (intr, priv)) (s_body, b_body) tb ->
  sail_run (with_registers_and_bus fallback) (Sail.handle_interrupt intr priv)
    (s_body, b_body) tt (s_trap, b_trap) th ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_trap = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_trap = None ->
  exists tr, sail_macro_step (with_registers_and_bus fallback) step_no exit_wait (fun _ => true)
    s b false (tick_clock_state (interrupt_try_step_state s_trap)) b_trap tr.
Proof.
  intros Hirq Hactive Hbody Hhandler Hafter Hno_trigger.
  destruct (sail_try_step_interrupt_from_handler fallback step_no exit_wait
    s b s_irq b_irq s_body b_body s_trap b_trap intr priv ti tb th
    Hirq Hactive Hbody Hhandler Hafter Hno_trigger) as [tr Hstep].
  destruct (sail_tick_clock_exact reject_effects (interrupt_try_step_state s_trap))
    as [tc Hclock].
  exists (tr ++ (tc ++ nil))%list. unfold sail_macro_step, sail_macro_program.
  eapply sail_run_bind; [exact Hstep |].
  cbn beta iota. eapply sail_run_bind.
  - exact (lift_register_fragment fallback b_trap _ _ _ _ _ _ Hclock).
  - constructor.
Qed.

Corollary sail_macro_machine_interrupt_from_inner_exact {B}
    (fallback : effect_handler_on (ST.regstate * B)) step_no exit_wait
    s b s_irq s_trap intr dest ti tb tt_inner :
  sail_run (with_registers_and_bus fallback) (Sail.update_mip tt)
    (s, b) tt (s_irq, b) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  let s_body := sample_retirement_state s_irq in
  sail_run (with_registers_and_bus fallback) (Sail.run_hart_active step_no)
    (s_body, b) (ST.Step_Pending_Interrupt (intr, ST.Machine)) (s_body, b) tb ->
  sail_run (with_registers reject_effects)
    (Sail.trap_handler_inner ST.Machine (ST.Interrupt intr) (sail_pc s_body))
    s_body dest s_trap tt_inner ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_trap = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_trap = None ->
  exists s' tr,
    sail_macro_step (with_registers_and_bus fallback) step_no exit_wait (fun _ => true)
      s b false s' b tr /\
    s' = tick_clock_state (interrupt_try_step_state (put_sail_nextpc s_trap dest)) /\
    sail_pc s' = dest /\
    ST.register_lookup sail_minstret_reg s' = ST.register_lookup sail_minstret_reg s_trap /\
    ST.register_lookup sail_mtime_reg s' = bv_add_Z (ST.register_lookup sail_mtime_reg s_trap) 1.
Proof.
  intros Hirq Hactive s_body Hbody Hinner Hafter Hno_trigger.
  destruct (sail_handle_machine_interrupt_from_inner s_body intr dest s_trap
    tt_inner Hinner) as [th Hhandler].
  set (s_next := put_sail_nextpc s_trap dest).
  assert (Hafter' : ST.register_lookup SailPostlude.sail_hart_state_reg s_next = ST.HART_ACTIVE tt).
  { unfold s_next, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hno_trigger' : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_next = None).
  { unfold s_next, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  destruct (sail_macro_interrupt_from_handler fallback step_no exit_wait
    s b s_irq b s_body b s_next b intr ST.Machine ti tb th Hirq Hactive Hbody
    (lift_register_fragment fallback b _ _ _ _ _ _ Hhandler) Hafter' Hno_trigger')
    as [tr Hmacro].
  eexists _, tr. split; [exact Hmacro |].
  split; [reflexivity |]. split.
  - unfold sail_pc. rewrite tick_clock_lookup_other by reflexivity.
    unfold interrupt_try_step_state.
    rewrite SailPostlude.sail_postlude_dispatch_lookup_other by reflexivity.
    change (sail_pc (put_sail_pc s_next (sail_nextpc s_next)) = dest).
    rewrite sail_pc_put_pc. unfold s_next. apply sail_nextpc_put_nextpc.
  - rewrite interrupt_tick_minstret, interrupt_tick_mtime.
    unfold s_next, put_sail_nextpc. split.
    + exact (register_lookup_set_other sail_nextpc_reg sail_minstret_reg dest s_trap eq_refl).
    + now rewrite (register_lookup_set_other sail_nextpc_reg sail_mtime_reg dest s_trap eq_refl).
Qed.

Corollary sail_macro_machine_interrupt_from_inner {B}
    (fallback : effect_handler_on (ST.regstate * B)) step_no exit_wait
    s b s_irq s_trap intr dest ti tb tt_inner :
  sail_run (with_registers_and_bus fallback) (Sail.update_mip tt)
    (s, b) tt (s_irq, b) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  let s_body := sample_retirement_state s_irq in
  sail_run (with_registers_and_bus fallback) (Sail.run_hart_active step_no)
    (s_body, b) (ST.Step_Pending_Interrupt (intr, ST.Machine)) (s_body, b) tb ->
  sail_run (with_registers reject_effects)
    (Sail.trap_handler_inner ST.Machine (ST.Interrupt intr) (sail_pc s_body))
    s_body dest s_trap tt_inner ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_trap = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_trap = None ->
  exists s' tr,
    sail_macro_step (with_registers_and_bus fallback) step_no exit_wait (fun _ => true)
      s b false s' b tr /\
    sail_pc s' = dest /\
    ST.register_lookup sail_minstret_reg s' = ST.register_lookup sail_minstret_reg s_trap /\
    ST.register_lookup sail_mtime_reg s' = bv_add_Z (ST.register_lookup sail_mtime_reg s_trap) 1.
Proof.
  intros Hirq Hactive s_body Hbody Hinner Hafter Hno_trigger.
  destruct (sail_macro_machine_interrupt_from_inner_exact fallback step_no exit_wait
    s b s_irq s_trap intr dest ti tb tt_inner Hirq Hactive Hbody Hinner Hafter Hno_trigger)
    as (s' & tr & Hmacro & _ & Hrest).
  exists s', tr. auto.
Qed.
