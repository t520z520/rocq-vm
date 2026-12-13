From Stdlib Require Import List ZArith.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR FloatOps Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SeqMacro StoreBuffer
  PCBridge ClockBridge XRegBridge SailPostlude TryStepSuccess HartStateEquiv
  FenceEquiv PrivEquiv_MretSretMacro MachineRegisterEquiv
  WfiEquiv WfiEquivWake WfiEquiv_EntryMacro WfiBoundary SailIrqUpdate.

Import ListNotations.
Open Scope Z_scope.

Local Lemma wfi_retirement_buffer_frame h :
  hart_sbuf h = [] -> set_sbuf h [] = h.
Proof. destruct h; cbn; intros ->; reflexivity. Qed.

Local Lemma wfi_updates_pc_only h pc :
  set_icache (set_tlb (set_pc h pc) (hart_tlb h)) (hart_icache h) = set_pc h pc.
Proof. destruct h; reflexivity. Qed.

(** After the waiting body returns Retire_Success, both sides commit the
    saved fallthrough and account for the retirement and following tick. *)
Theorem wfi_successful_wake_macro_preserves_R_hart `{FloatOps} {B : Type}
    cfg irqs mtime (bus : BusSlaveRel B)
    (fallback : effect_handler_on (ST.regstate * B)) step_no exit_wait
    h b s s_irq s_body info ti tb :
  let h_active := set_wait h false in
  let h' := retire_waiting_wfi h in
  let s' := tick_clock_state (successful_try_step_state s_body) in
  hart_wait h = true ->
  step_waiting_wfi irqs mtime h = h' ->
  sail_run (with_registers_and_bus fallback) (Sail.update_mip tt) (s, b) tt (s_irq, b) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_WAITING (ST.WAIT_WFI, info) ->
  sail_run (with_registers_and_bus fallback) (Sail.run_hart_waiting step_no ST.WAIT_WFI info exit_wait)
    (sample_retirement_state s_irq, b)
    (ST.Step_Execute (ST.Retire_Success tt, info)) (s_body, b) tb ->
  R_hart h_active s_body ->
  sail_nextpc s_body = bv_add_Z (hart_pc h) 4 ->
  clock_gate s_body (ST.register_lookup ClockBridge.sail_priv_reg s_body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0) ->
  ST.register_lookup sail_minstret_increment_reg s_body =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2) ->
  exists tr,
    hart_seq_macro_step cfg irqs mtime bus h b [] h' b /\
    sail_macro_step (with_registers_and_bus fallback) step_no exit_wait (fun _ => true)
      s b false s' b tr /\
    R_hart h' s'.
Proof.
  intros h_active h' s' Hwait Hretire Hirq Hstate Hbody Hrel Hnext Hcy Hir.
  assert (Hactive : hart_wait h_active = false) by reflexivity.
  pose proof (R_hart_active h_active s_body Hrel Hactive) as Hbody_active.
  pose proof (R_hart_no_trigger_index h_active s_body Hrel) as Hno_trigger.
  destruct (sail_macro_success_from_wfi fallback step_no exit_wait
    s b s_irq b s_body b info ti tb Hirq Hstate Hbody Hbody_active Hno_trigger) as [tr Hmacro].
  pose proof (R_hart_sbuf_nil _ _ Hrel) as Hempty.
  exists tr. split.
  - assert (Hh'empty : hart_sbuf h' = []) by exact Hempty.
    pose proof (wfi_retirement_buffer_frame h' Hh'empty) as Hclean.
    rewrite <- Hclean at 1.
    replace (@nil BusTxn) with (hart_event_txns HInternal ++ map drain_txn (hart_sbuf h'))
      by (rewrite Hh'empty; reflexivity).
    eapply SeqMacro with (b1 := b).
    + exact Hempty.
    + rewrite <- Hretire. now apply BoundaryWait.
    + constructor.
    + rewrite Hh'empty. constructor.
  - split; [exact Hmacro |].
    set (next := sail_nextpc s_body) in *.
    set (s_pc := put_sail_pc s_body next).
    set (h_pc := set_pc h_active next).
    pose proof (R_hart_set_pc_tlb_icache h_active s_body next
      (hart_tlb h_active) (hart_icache h_active) Hrel) as Hcomm.
    rewrite wfi_updates_pc_only in Hcomm.
    change (R_hart h_pc s_pc) in Hcomm.
    assert (Hp : R_pc h' (account_dispatch_state true s_pc)).
    { unfold R_pc. rewrite account_dispatch_preserves_pc.
      unfold s_pc. rewrite sail_pc_put_pc, Hnext. reflexivity. }
    assert (Hx : R_xregs h' (account_dispatch_state true s_pc)).
    { intro r. rewrite account_dispatch_preserves_xread. unfold s_pc.
      rewrite pc_write_preserves_xread.
      exact (R_hart_xregs _ _ Hrel r). }
    set (inc_cy := negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0)) in *.
    set (inc_ir := negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2)) in *.
    assert (Hcy_pc : clock_gate s_pc (ST.register_lookup ClockBridge.sail_priv_reg s_pc) = inc_cy).
    { unfold s_pc, put_sail_pc, clock_gate. now rewrite !register_lookup_set_other by reflexivity. }
    assert (Hir_pc : (true && ST.register_lookup sail_minstret_increment_reg s_pc)%bool = inc_ir).
    { unfold s_pc, put_sail_pc. now rewrite register_lookup_set_other by reflexivity. }
    assert (Hno_pc : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_pc = None).
    { unfold s_pc, put_sail_pc. now rewrite register_lookup_set_other by reflexivity. }
    destruct (sail_counter_dispatch_suffix_agrees reject_effects true inc_cy inc_ir
      (hart_csr h_pc) s_pc (R_hart_counters _ _ Hcomm) Hcy_pc Hir_pc Hno_pc)
      as (tr_account & _ & Hcounter).
    change (R_hart h' (account_dispatch_state true s_pc)).
    eapply R_hart_bump_account_dispatch with (h := h_pc) (inc_cy := inc_cy) (inc_ir := inc_ir);
      try exact Hcomm; try exact Hp; try exact Hx; try exact Hcounter;
      try reflexivity.
    unfold h', h_pc, retire_waiting_wfi. now rewrite Hnext.
Qed.

Lemma R_hart_set_wfi_active h s :
  R_hart h s -> R_hart (set_wait h false) (sail_wake_active_state s).
Proof.
  intro H. apply R_hart_set_wait_state; [exact H |].
  unfold R_wait, sail_hart_state. change (hart_wait (set_wait h false)) with false.
  unfold sail_wake_active_state. rewrite register_lookup_set_same.
  split.
  - split; [discriminate | intros (reason & info & Hbad); discriminate].
  - split; reflexivity.
Qed.

(* Once the platform IRQ update and the pending read agree, a genuine
   pending wake supplies its generated body and commits the saved PC. *)
Theorem wfi_pending_wake_macro `{FloatOps} {B : Type}
    cfg irqs mtime (bus : BusSlaveRel B)
    (fallback : effect_handler_on (ST.regstate * B)) step_no exit_wait
    h b s s_irq ti tm :
  let sampled := sample_retirement_state s_irq in
  hart_wait h = true ->
  R_hart h s_irq ->
  R_wfi_boundary h s_irq ->
  sail_run (with_registers_and_bus fallback) (Sail.update_mip tt) (s, b) tt (s_irq, b) ti ->
  sail_run (with_registers reject_effects) (Sail.read_mip ST.IncludePlatformInterrupts)
    sampled (get_mip (hart_csr h) irqs mtime) sampled tm ->
  pending_interrupts (hart_csr h) irqs mtime <> Z_to_bv 64 0 ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup ClockBridge.sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup ClockBridge.sail_priv_reg s_irq) = ('b"0") ->
  exists s' tr,
    hart_seq_macro_step cfg irqs mtime bus h b [] (retire_waiting_wfi h) b /\
    sail_macro_step (with_registers_and_bus fallback) step_no exit_wait (fun _ => true)
      s b false s' b tr /\
    R_hart (retire_waiting_wfi h) s'.
Proof.
  intros sampled Hwaiting Hrel Hboundary Hirq Hmip Hpending Hcy Hir.
  destruct (Hboundary Hwaiting) as (info & Hstate & Hinsn & Hnext).
  set (s_body := sail_wake_active_state sampled).
  pose proof (R_hart_sample_retirement _ _ Hrel) as Hsample.
  assert (Hmie : ST.register_lookup r_mie sampled = csr_mie (hart_csr h)).
  { exact (R_mc_mie _ _ (R_hart_machine_csrs _ _ Hsample)). }
  destruct (sail_should_wake_agrees reject_effects sampled (hart_csr h) irqs mtime tm Hmip Hmie)
    as [tw Hw].
  rewrite bool_decide_eq_false_2 in Hw by exact Hpending.
  destruct (sail_run_hart_waiting_wake_success reject_effects sampled step_no ST.WAIT_WFI
    info exit_wait (ex_intro _ tw Hw)) as [tb Hbody].
  assert (Hbody_bus : sail_run (with_registers_and_bus fallback)
    (Sail.run_hart_waiting step_no ST.WAIT_WFI info exit_wait)
    (sampled, b) (ST.Step_Execute (ST.Retire_Success tt, info)) (s_body, b) tb).
  { eapply (sail_run_embed (with_registers reject_effects) (with_registers_and_bus fallback)
      (fun r => (r, b))); [|exact Hbody].
    intros T oc p answer q Hrun. destruct oc;
      cbn [with_registers reject_effects] in Hrun; try discriminate;
      inversion Hrun; reflexivity. }
  assert (Hnext_body : sail_nextpc s_body = bv_add_Z (hart_pc h) 4).
  { unfold s_body, sail_wake_active_state, sail_nextpc, sampled.
    now rewrite register_lookup_set_other, sample_retirement_lookup_other by reflexivity. }
  assert (Hcy_body :
    clock_gate s_body (ST.register_lookup ClockBridge.sail_priv_reg s_body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0)).
  { unfold s_body, sail_wake_active_state, clock_gate, sampled.
    rewrite !register_lookup_set_other, !sample_retirement_lookup_other by reflexivity.
    exact (clock_gate_agrees _ _ _ (R_hart_counter_inhibit _ _ Hrel) Hcy). }
  assert (Hir_body :
    ST.register_lookup sail_minstret_increment_reg s_body =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2)).
  { unfold s_body, sail_wake_active_state, sampled.
    rewrite register_lookup_set_other by reflexivity. rewrite sample_retirement_latch.
    exact (retire_gate_agrees _ _ _ (R_hart_counter_inhibit _ _ Hrel) Hir). }
  exists (tick_clock_state (successful_try_step_state s_body)).
  eapply wfi_successful_wake_macro_preserves_R_hart;
    try eassumption.
  - now apply step_waiting_wfi_pending_exit.
  - now apply R_hart_set_wfi_active.
Qed.
