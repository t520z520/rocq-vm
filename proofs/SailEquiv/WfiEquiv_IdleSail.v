From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR FloatOps Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  ClockBridge SailPostlude HartStateEquiv SeqMacro StoreBuffer WfiEquivWake WfiEquiv_EntryMacro.

Import ListNotations.
Open Scope Z_scope.

(* When the generated wake test is false and forced exit is disabled,
   the waiting WFI returns Step_Waiting and leaves the register state alone. *)
Theorem sail_run_hart_waiting_wfi_idle fallback s step_no info
    (Hnowake : exists tr, sail_run (with_registers fallback)
      (Sail.shouldWakeForInterrupt tt) s false s tr) :
  exists tr, sail_run (with_registers fallback)
    (Sail.run_hart_waiting step_no ST.WAIT_WFI info false) s
    (ST.Step_Waiting ST.WAIT_WFI) s tr.
Proof.
  destruct Hnowake as [tw Hnowake].
  eexists. eapply sail_run_bind; [exact Hnowake |].
  cbn beta iota.
  cbn [Sail.get_config_print_instr].
  eapply run_sail_sound with (fuel := 4%nat).
  cbn [run_sail with_registers ST.Defs.bind ST.Defs.bind0 ST.Interface.iMon_bind
       ST.Defs.returnm ST.returnM ST.Defs.read_reg ST.Defs.write_reg
       Sail.get_config_print_instr].
  reflexivity.
Qed.

Local Lemma lift_idle_register_run {B A}
    (fallback : effect_handler_on (ST.regstate * B)) b (m : ST.M A) s v s' tr :
  sail_run (with_registers reject_effects) m s v s' tr ->
  sail_run (with_registers_and_bus fallback) m (s, b) v (s', b) tr.
Proof.
  apply (sail_run_embed _ _ (fun r => (r, b))).
  intros T oc r ans r' H. destruct oc;
    cbn [with_registers reject_effects] in H; try discriminate H; inversion H; reflexivity.
Qed.

Theorem sail_try_step_stays_in_wfi {B}
    (fallback : effect_handler_on (ST.regstate * B)) step_no h_info s s_irq b tr_irq :
  let sampled := sample_retirement_state s_irq in
  sail_run (with_registers_and_bus fallback) (Sail.update_mip tt) (s, b) tt (s_irq, b) tr_irq ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_WAITING (ST.WAIT_WFI, h_info) ->
  (exists tr, sail_run (with_registers reject_effects) (Sail.shouldWakeForInterrupt tt)
    sampled false sampled tr) ->
  exists tr, sail_run (with_registers_and_bus fallback) (Sail.try_step step_no false)
    (s, b) true (sampled, b) tr.
Proof.
  intros sampled Hirq Hstate Hnowake.
  destruct (SailPostlude.sail_read_reg_runs reject_effects s_irq ClockBridge.sail_priv_reg)
    as [tr_priv Hpriv].
  destruct (sail_retire_gate_runs reject_effects s_irq
    (ST.register_lookup ClockBridge.sail_priv_reg s_irq)) as [tr_gate Hgate].
  destruct (SailPostlude.sail_read_reg_runs reject_effects sampled
    SailPostlude.sail_hart_state_reg) as [tr_status Hstatus].
  assert (Hwaiting : ST.register_lookup SailPostlude.sail_hart_state_reg sampled =
    ST.HART_WAITING (ST.WAIT_WFI, h_info)).
  { unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (sail_run_hart_waiting_wfi_idle reject_effects sampled step_no h_info Hnowake)
    as [tr_idle Hidle].
  eexists. unfold Sail.try_step, Sail.ext_pre_step_hook; cbn beta iota zeta.
  eapply sail_run_bind.
  { eapply sail_run_bind;
    [exact Hirq | exact (lift_idle_register_run fallback b _ _ _ _ _ Hpriv)]. }
  eapply sail_run_bind; [exact (lift_idle_register_run fallback b _ _ _ _ _ Hgate) |].
  eapply sail_run_bind.
  { eapply sail_run_bind; [|exact (lift_idle_register_run fallback b _ _ _ _ _ Hstatus)].
    econstructor; [reflexivity | constructor]. }
  rewrite Hwaiting.
  eapply sail_run_bind; [exact (lift_idle_register_run fallback b _ _ _ _ _ Hidle) |].
  cbn beta iota zeta.
  eapply run_sail_sound with (fuel := 5%nat).
  cbn [run_sail with_registers_and_bus ST.Defs.bind ST.Defs.bind0
    ST.Interface.iMon_bind ST.Defs.returnm ST.returnM ST.Defs.read_reg].
  unfold SailPostlude.sail_hart_state_reg in Hwaiting.
  rewrite Hwaiting.
  cbn [run_sail Sail.hart_is_waiting ST.Defs.assert_exp ST.Defs.returnm
    ST.Interface.iMon_bind ST.Defs.read_reg with_registers_and_bus].
  rewrite Hwaiting. reflexivity.
Qed.

(** The idle schedule advances time and mcycle without completing the
    waiting instruction. The input reads have already matched at the
    IRQ update and the retirement-sampled boundary. *)
Theorem wfi_idle_macro_preserves_R_hart `{FloatOps} {B : Type}
    cfg irqs mtime (bus : BusSlaveRel B)
    (fallback : effect_handler_on (ST.regstate * B)) step_no h_info h s s_irq b tr_irq :
  let sampled := sample_retirement_state s_irq in
  sail_run (with_registers_and_bus fallback) (Sail.update_mip tt) (s, b) tt (s_irq, b) tr_irq ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_WAITING (ST.WAIT_WFI, h_info) ->
  (exists tr, sail_run (with_registers reject_effects) (Sail.shouldWakeForInterrupt tt)
    sampled false sampled tr) ->
  R_hart h sampled ->
  pending_interrupts (hart_csr h) irqs mtime = Z_to_bv 64 0 ->
  irq_exit_wfi irqs = false ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) sampled)
    (ST.register_lookup ClockBridge.sail_priv_reg sampled) = ('b"0") ->
  exists tr,
    hart_seq_macro_step cfg irqs mtime bus h b [] (tick_waiting_hart h) b /\
    sail_macro_step (with_registers_and_bus fallback) step_no false (fun _ => true)
      s b true (tick_clock_state sampled) b tr /\
    R_hart (tick_waiting_hart h) (tick_clock_state sampled).
Proof.
  intros sampled Hirq Hstate Hnowake Hrel Hquiet Hnoexit Hfilter.
  destruct (sail_try_step_stays_in_wfi fallback step_no h_info s s_irq b tr_irq
    Hirq Hstate Hnowake) as [tr_step Hstep].
  destruct (sail_tick_clock_exact reject_effects sampled) as [tr_tick Htick].
  pose proof (R_hart_sbuf_nil _ _ Hrel) as Hempty.
  assert (Hwaiting : hart_wait h = true).
  { apply (proj2 (proj1 (R_hart_wait _ _ Hrel))).
    exists ST.WAIT_WFI, h_info. unfold sail_hart_state, sampled.
    now rewrite sample_retirement_lookup_other by reflexivity. }
  exists (tr_step ++ tr_tick ++ []). split.
  - set (h' := tick_waiting_hart h).
    assert (Hh'empty : hart_sbuf h' = []) by exact Hempty.
    assert (Hh'clean : set_sbuf h' [] = h').
    { clearbody h'. destruct h'; cbn in Hh'empty; subst; reflexivity. }
    rewrite <- Hh'clean at 1.
    replace (@nil BusTxn) with (hart_event_txns HInternal ++ map drain_txn (hart_sbuf h'))
      by (rewrite Hh'empty; reflexivity).
    eapply SeqMacro with (b1 := b).
    + exact Hempty.
    + replace h' with (step_waiting_wfi irqs mtime h)
        by (unfold h'; now apply step_waiting_wfi_timed_stay).
      now apply BoundaryWait.
    + constructor.
    + rewrite Hh'empty. constructor.
  - split.
    + unfold sail_macro_step, sail_macro_program.
      eapply sail_run_bind; [exact Hstep |].
      eapply sail_run_bind;
        [exact (lift_idle_register_run fallback b _ _ _ _ _ Htick) | constructor].
    + now apply R_hart_waiting_tick.
Qed.
