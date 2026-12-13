From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import Ast CSR FloatOps Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge ClockBridge PCBridge
  XRegBridge SailPostlude MachineRegisterEquiv HartStateEquiv WfiEquiv
  SailRun SailMacro SeqMacro StoreBuffer.

Import ListNotations.
Open Scope Z_scope.

Local Ltac reduce_wait_tick :=
  cbn [tick_waiting_hart set_csr bump_counters bump_counters_with set_counters].

Local Ltac frame_wait_tick :=
  reduce_wait_tick; rewrite tick_clock_lookup_other by reflexivity.

Local Lemma tick_waiting_fread s r :
  sail_fread (tick_clock_state s) r = sail_fread s r.
Proof.
  unfold sail_fread. apply (@tick_clock_lookup_other (ST.R_bitvector_64 (sail_freg r)) s);
    cbn [sail_mtime_reg sail_mcycle_reg ST.register_beq ST.register_bitvector_64_beq];
    apply Z.eqb_neq;
    pose proof (sail_freg_num_range r) as Hr;
    lazymatch goal with
    | |- ?ord <> ?dst =>
      let n := eval vm_compute in dst in change (ord <> n); lia
    end.
Qed.

(** The clock continues during WFI without a retirement. This frame is
    shared by the entry round and by each round that remains asleep. *)
Theorem R_hart_waiting_tick h s :
  R_hart h s ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
    (ST.register_lookup ClockBridge.sail_priv_reg s) = ('b"0") ->
  R_hart (tick_waiting_hart h) (tick_clock_state s).
Proof.
  intros H Hfilter.
  pose proof (clock_gate_agrees _ _ _ (R_hart_counter_inhibit _ _ H) Hfilter) as Hgate.
  destruct H as [Hpc Hx Hpriv Hmc Hsc Hextra Hcnt Hinh Hf Hfcsr Hpmp Hwait Hboundary].
  constructor.
  - change (hart_pc h = sail_pc (counter_suffix_state false s)).
    rewrite counter_suffix_preserves_pc. exact Hpc.
  - unfold R_xregs in *. intro r. unfold read_xreg. reduce_wait_tick.
    change (read_xreg h r = sail_xread (counter_suffix_state false s) r).
    rewrite counter_suffix_preserves_xread. apply Hx.
  - unfold R_privilege in *. frame_wait_tick. exact Hpriv.
  - destruct Hmc. constructor; frame_wait_tick; assumption.
  - destruct Hsc. constructor; frame_wait_tick; assumption.
  - destruct Hextra. constructor; frame_wait_tick; assumption.
  - destruct Hcnt as [Hcy Hir]. split.
    + change ((if negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0)
        then bv_add_Z (csr_mcycle (hart_csr h)) 1 else csr_mcycle (hart_csr h)) =
        ST.register_lookup sail_mcycle_reg (tick_clock_state s)).
      rewrite tick_clock_mcycle, Hgate, Hcy. reflexivity.
    + change (csr_minstret (hart_csr h) =
        ST.register_lookup sail_minstret_reg (tick_clock_state s)).
      rewrite tick_clock_preserves_minstret. exact Hir.
  - unfold R_counter_inhibit in *. frame_wait_tick. exact Hinh.
  - unfold R_fregs in *. intro r. reduce_wait_tick. rewrite tick_waiting_fread. apply Hf.
  - unfold R_fcsr in *. frame_wait_tick. exact Hfcsr.
  - destruct Hpmp as [Hcfg Haddr]. constructor; intro i.
    + unfold sail_pmpcfg_at in *. frame_wait_tick. exact (Hcfg i).
    + unfold sail_pmpaddr_at in *. frame_wait_tick. exact (Haddr i).
  - unfold R_wait, sail_hart_state in *. frame_wait_tick. exact Hwait.
  - destruct Hboundary. constructor; reduce_wait_tick.
    + assumption.
    + rewrite tick_clock_lookup_other by reflexivity. assumption.
    + rewrite tick_clock_lookup_other by reflexivity. assumption.
    + rewrite tick_clock_lookup_other by reflexivity. assumption.
Qed.


Local Ltac frame_wait_entry :=
  rewrite register_lookup_set_other by reflexivity.

Lemma R_hart_set_wait_state h s waiting state :
  R_hart h s ->
  R_wait (set_wait h waiting) (ST.register_set SailPostlude.sail_hart_state_reg state s) ->
  R_hart (set_wait h waiting) (ST.register_set SailPostlude.sail_hart_state_reg state s).
Proof.
  intros [Hpc Hx Hpriv Hmc Hsc Hextra Hcnt Hinh Hf Hfcsr Hpmp Hwait Hboundary] Hnew.
  constructor.
  - unfold R_pc, sail_pc in *. frame_wait_entry. exact Hpc.
  - unfold R_xregs in *. intro r. unfold sail_xread.
    destruct (sail_xreg r) eqn:Hr; [frame_wait_entry |];
      specialize (Hx r); unfold sail_xread in Hx; rewrite Hr in Hx; exact Hx.
  - unfold R_privilege in *. frame_wait_entry. exact Hpriv.
  - destruct Hmc. constructor; frame_wait_entry; assumption.
  - destruct Hsc. constructor; frame_wait_entry; assumption.
  - destruct Hextra. constructor; frame_wait_entry; assumption.
  - destruct Hcnt. constructor; frame_wait_entry; assumption.
  - unfold R_counter_inhibit in *. frame_wait_entry. exact Hinh.
  - unfold R_fregs, sail_fread in *. intro r. frame_wait_entry. apply Hf.
  - unfold R_fcsr in *. frame_wait_entry. exact Hfcsr.
  - destruct Hpmp as [Hcfg Haddr]. constructor; intro i.
    + unfold sail_pmpcfg_at in *. frame_wait_entry. apply Hcfg.
    + unfold sail_pmpaddr_at in *. frame_wait_entry. apply Haddr.
  - exact Hnew.
  - destruct Hboundary. constructor; [assumption | ..]; frame_wait_entry; assumption.
Qed.

Lemma R_hart_set_wfi_wait h s info :
  R_hart h s ->
  R_hart (set_wait h true) (sail_wfi_wait_state s info).
Proof.
  intro H. apply R_hart_set_wait_state; [exact H |].
  unfold R_wait, sail_hart_state.
  change ((true = true <->
      exists reason info',
        ST.register_lookup SailPostlude.sail_hart_state_reg (sail_wfi_wait_state s info) =
          ST.HART_WAITING (reason, info')) /\
    (true = false <-> ST.register_lookup SailPostlude.sail_hart_state_reg
      (sail_wfi_wait_state s info) = ST.HART_ACTIVE tt)).
  rewrite sail_wfi_wait_state_hart. split.
  - split; [intros _; now exists ST.WAIT_WFI, info | reflexivity].
  - split; discriminate.
Qed.

Theorem R_hart_wfi_entry_tick cfg h s info len :
  cfg_wfi_is_nop cfg = false ->
  R_hart h s ->
  let waiting := sail_wfi_wait_state s info in
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) waiting)
    (ST.register_lookup ClockBridge.sail_priv_reg waiting) = ('b"0") ->
  R_hart (enter_wfi cfg h len) (tick_clock_state waiting).
Proof.
  intros Hnop Hrel waiting Hfilter. unfold waiting in *.
  pose proof (R_hart_waiting_tick _ _ (R_hart_set_wfi_wait h s info Hrel) Hfilter) as H.
  unfold enter_wfi. rewrite Hnop.
  change (R_hart (tick_waiting_hart (set_wait h true))
    (tick_clock_state (sail_wfi_wait_state s info))). exact H.
Qed.

Local Lemma wfi_clean_buffer_identity h : hart_sbuf h = [] -> set_sbuf h [] = h.
Proof. destruct h; cbn; intros ->; reflexivity. Qed.

(** The entry shell preserves the full hart relation once the matched fetch,
    active WFI body, and IRQ update have supplied the pre-wait state. *)
Theorem wfi_entry_macro_preserves_R_hart `{FloatOps} {B : Type}
    cfg irqs mtime (bus : BusSlaveRel B)
    (fallback : effect_handler_on (ST.regstate * B)) step_no exit_wait
    h b txns len raw tlb1 ic1 s s_irq b_irq s_body b_body info ti tb :
  let h_body := set_icache (set_tlb h tlb1) ic1 in
  let h' := enter_wfi cfg h_body len in
  let s_wait := sail_wfi_wait_state s_body info in
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns (FetchOk len raw (Some I_WFI) tlb1 ic1) ->
  hart_priv h = PrivM \/ hart_priv h = PrivS ->
  cfg_wfi_is_nop cfg = false ->
  bus_txns_step bus txns b b_body ->
  sail_run (with_registers_and_bus fallback) (Sail.update_mip tt)
    (s, b) tt (s_irq, b_irq) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run (with_registers_and_bus fallback) (Sail.run_hart_active step_no)
    (sample_retirement_state s_irq, b_irq)
    (ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI, info)) (s_body, b_body) tb ->
  R_hart h_body s_body ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_wait)
    (ST.register_lookup ClockBridge.sail_priv_reg s_wait) = ('b"0") ->
  exists tr,
    hart_seq_macro_step cfg irqs mtime bus h b txns h' b_body /\
    sail_macro_step (with_registers_and_bus fallback) step_no exit_wait (fun _ => true)
      s b true (tick_clock_state s_wait) b_body tr /\
    R_hart h' (tick_clock_state s_wait).
Proof.
  intros h_body h' s_wait Hempty Hwait Hselect Hfetch Hpriv Hnop Hbus
    Hirq Hactive Hsail Hrel Hfilter.
  assert (Hbody_wait : hart_wait h_body = false) by exact Hwait.
  pose proof (R_hart_active h_body s_body Hrel Hbody_wait) as Hsail_active.
  destruct (sail_try_step_enter_wfi_wait_from_body fallback step_no exit_wait
    s b s_irq b_irq s_body b_body info ti tb Hirq Hactive Hsail Hsail_active)
    as [tr_step Hstep].
  destruct (sail_tick_clock_exact reject_effects s_wait) as [tr_tick Htick].
  assert (Htick_bus : sail_run (with_registers_and_bus fallback) (Sail.tick_clock tt)
    (s_wait, b_body) tt (tick_clock_state s_wait, b_body) tr_tick).
  { eapply (sail_run_embed (with_registers reject_effects)
      (with_registers_and_bus fallback) (fun r => (r, b_body))); [|exact Htick].
    intros T oc r v r' Heff. destruct oc;
      cbn [with_registers reject_effects] in Heff; try discriminate Heff;
      inversion Heff; reflexivity. }
  exists (tr_step ++ tr_tick ++ []). split.
  - assert (Hh'empty : hart_sbuf h' = []).
    { unfold h', enter_wfi. rewrite Hnop. exact Hempty. }
    pose proof (wfi_clean_buffer_identity h' Hh'empty) as Hh'clean.
    rewrite <- Hh'clean at 1.
    replace txns with (hart_event_txns (HBus txns) ++ map drain_txn (hart_sbuf h'))
      by (cbn; rewrite Hh'empty, app_nil_r; reflexivity).
    eapply SeqMacro with (b1 := b_body).
    + exact Hempty.
    + constructor. unfold h', h_body. eapply Step_WFI; eassumption.
    + exact Hbus.
    + rewrite Hh'empty. constructor.
  - split.
    + unfold sail_macro_step, sail_macro_program.
      eapply sail_run_bind; [exact Hstep |].
      eapply sail_run_bind; [exact Htick_bus | constructor].
    + unfold h', s_wait. now apply R_hart_wfi_entry_tick.
Qed.
