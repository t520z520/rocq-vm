From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailIrqUpdate ClockBridge PCBridge IrqEquivTimerProfile IrqEquivTrapBoundary
  TryStepIllegal EcallEbreakEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Lemma transform_exception_context_no_h ctx info :
  Sail.transform_exception_context ctx info = ST.returnM ctx.
Proof.
  unfold Sail.transform_exception_context.
  rewrite H_false. reflexivity.
Qed.

(* The virtual delegation query can read cur_privilege even when H is
   disabled. A machine-mode input makes its result false. *)
Local Lemma exception_virtual_delegatee_machine_runs s idx :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers reject_effects)
    (ST.Defs.and_boolM
      (ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.hedeleg))
        (fun v => ST.returnM (Sail.bit_to_bool (access_vec_dec v idx))))
      (Sail.inVirtualPrivilege tt))
    s false s tr.
Proof.
  intro Hpriv.
  change (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = ST.Machine) in Hpriv.
  unfold ST.Defs.and_boolM.
  eapply bind_exists with
    (v := Sail.bit_to_bool (access_vec_dec
      (ST.register_lookup (ST.R_bitvector_64 ST.hedeleg) s) idx)) (s1 := s).
  - eapply bind_exists; [apply read_reg_runs |].
    cbn beta zeta. apply return_runs.
  - cbn beta zeta.
    destruct (Sail.bit_to_bool (access_vec_dec
      (ST.register_lookup (ST.R_bitvector_64 ST.hedeleg) s) idx)).
    + unfold Sail.inVirtualPrivilege. eexists.
      eapply SailRunNext; [reflexivity |].
      cbn beta zeta. rewrite Hpriv. constructor.
    + apply return_runs.
Qed.

Lemma exception_delegatee_machine_runs s exc :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.exception_delegatee exc ST.Machine) s ST.Machine s tr.
Proof.
  intros Hpriv HS.
  destruct (Ext_S_true_runs reject_effects s _ eq_refl HS) as [ts Hs].
  unfold Sail.exception_delegatee.
  eapply bind_exists with
    (v := ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s) (s1 := s).
  - exact (read_reg_runs reject_effects s (ST.R_bitvector_64 ST.medeleg)).
  - cbn beta zeta.
    eapply bind_exists with (v := false) (s1 := s).
    + now apply exception_virtual_delegatee_machine_runs.
    + cbn beta zeta. eapply bind_exists.
      * unfold ST.Defs.and_boolM.
        eapply bind_exists with (v := true) (s1 := s).
        -- now exists ts.
        -- cbn beta zeta. apply return_runs.
      * cbn beta zeta.
        destruct (Sail.bit_to_bool (access_vec_dec
        (ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s)
        (uint (Sail.exceptionType_bits_forwards exc)))).
        -- rewrite H_false. apply return_runs.
        -- apply return_runs.
Qed.

Lemma sail_exception_handler_machine_from_inner s ctx pc dest s' ti :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run (with_registers reject_effects)
    (Sail.trap_handler_inner ST.Machine (ST.Exception ctx) pc) s dest s' ti ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.exception_handler ST.Machine ctx pc) s dest s' tr.
Proof.
  intros Hpriv HS Hinner. unfold Sail.exception_handler.
  eapply bind_exists with (v := ST.Machine) (s1 := s).
  - now apply exception_delegatee_machine_runs.
  - cbn beta zeta. cbn [Sail.get_config_print_exception].
    exists ti.
    exact (sail_machine_trap_handler_from_inner s (ST.Exception ctx) pc dest s' ti Hinner).
Qed.

(* The handler selected by the actual try_step Trap arm. *)
Lemma sail_machine_execute_trap_handler_from_inner s ctx pc dest s' info ti :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run (with_registers reject_effects)
    (Sail.trap_handler_inner ST.Machine (ST.Exception ctx) pc) s dest s' ti ->
  exists tr, sail_run (with_registers reject_effects)
    (ST.Defs.bind (Sail.transform_exception_context ctx info) (fun ctx' =>
      ST.Defs.bind (Sail.exception_handler ST.Machine ctx' pc) Sail.set_next_pc))
    s tt (put_sail_nextpc s' dest) tr.
Proof.
  intros Hpriv HS Hinner.
  rewrite transform_exception_context_no_h.
  change (exists tr, sail_run (with_registers reject_effects)
    (ST.Defs.bind (Sail.exception_handler ST.Machine ctx pc) Sail.set_next_pc)
    s tt (put_sail_nextpc s' dest) tr).
  eapply bind_exists with (v := dest) (s1 := s').
  - eapply sail_exception_handler_machine_from_inner; eassumption.
  - eexists. eapply SailRunNext; [reflexivity | constructor].
Qed.

Local Lemma execute_trap_lift_register_run {B}
    (fallback : effect_handler_on (ST.regstate * B)) b A (m : ST.M A) s v s' tr :
  sail_run (with_registers reject_effects) m s v s' tr ->
  sail_run (with_registers_and_bus fallback) m (s, b) v (s', b) tr.
Proof.
  apply (sail_run_embed _ _ (fun sr => (sr, b))).
  intros U oc p a p' H. destruct oc; cbn [with_registers reject_effects] in H;
    try discriminate; inversion H; reflexivity.
Qed.

Theorem sail_macro_active_trap_from_handler {B}
    (fallback : effect_handler_on (ST.regstate * B)) step_no exit_wait
    s b s_irq b_irq s_body b_body s_trap b_trap priv ctx pc info ti tb th :
  sail_run (with_registers_and_bus fallback) (Sail.update_mip tt)
    (s, b) tt (s_irq, b_irq) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run (with_registers_and_bus fallback) (Sail.run_hart_active step_no)
    (sample_retirement_state s_irq, b_irq)
    (ST.Step_Execute (ST.Trap (priv, ctx, pc), info)) (s_body, b_body) tb ->
  sail_run (with_registers_and_bus fallback)
    (ST.Defs.bind (Sail.transform_exception_context ctx info) (fun ctx' =>
      ST.Defs.bind (Sail.exception_handler priv ctx' pc) Sail.set_next_pc))
    (s_body, b_body) tt (s_trap, b_trap) th ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_trap = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_trap = None ->
  exists tr, sail_macro_step (with_registers_and_bus fallback) step_no exit_wait (fun _ => true)
    s b false (tick_clock_state (interrupt_try_step_state s_trap)) b_trap tr.
Proof.
  intros Hirq Hactive Hbody Hhandler Hafter Hno_trigger.
  assert (Hkind : sail_nonretiring_handler (ST.Step_Execute (ST.Trap (priv, ctx, pc), info))
    (ST.Defs.bind (Sail.transform_exception_context ctx info) (fun ctx' =>
      ST.Defs.bind (Sail.exception_handler priv ctx' pc) Sail.set_next_pc)))
    by constructor.
  destruct (sail_try_step_nonretiring_from_handler fallback step_no exit_wait
    s b s_irq b_irq s_body b_body s_trap b_trap (ST.HART_ACTIVE tt) _ _ ti tb th
    Hirq Hactive Hkind Hbody Hhandler Hafter Hno_trigger) as [tr Hstep].
  destruct (sail_tick_clock_exact reject_effects (interrupt_try_step_state s_trap))
    as [tc Hclock].
  exists (tr ++ (tc ++ nil))%list. unfold sail_macro_step, sail_macro_program.
  eapply sail_run_bind; [exact Hstep |].
  cbn beta iota. eapply sail_run_bind.
  - exact (execute_trap_lift_register_run fallback b_trap _ _ _ _ _ _ Hclock).
  - constructor.
Qed.
