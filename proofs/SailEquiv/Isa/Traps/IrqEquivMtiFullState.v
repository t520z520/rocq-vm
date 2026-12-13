(** Machine-timer interrupt trap writes and cycle accounting. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge ClockBridge XRegBridge SailPostlude Bitfield TrapEquivEntry
  MachineRegisterEquiv HartStateEquiv TrapEquivRegisters TrapEquivProjection
  PrivEquiv_MretSret EcallEbreakEquiv WfiEquiv_EntryMacro
  SailMacro SeqMacro SailIrqUpdate RamReadAdapter IrqEquivTrapBoundary
  IrqEquivMtiComposition PrivEquiv_MretSretMacro FenceEquiv TrapEquivMtiRun
  SailRunDeterminism StoreBuffer IrqEquivActive IrqEquivTimer.
From RocqVM.Base Require Import Platform.
From RocqVM.Bus Require Import Interface RAM.

Open Scope Z_scope.

Definition mti_hart_after_trap (h : HartState) : HartState :=
  apply_trap h true 7 (Z_to_bv 64 0).

Definition mti_sail_trap_post (s : ST.regstate) (pc : word64) : ST.regstate :=
  trap_machine_post_state s pc.

(** A canonical incoming SD bit is enough to derive the exact whole-word
    mstatus match.  The Sail helper handles the generated MPV/GVA writes and
    MPP encoding; [mstatus_sync_sd_preserves] handles the source's final SD
    recomputation. *)
Lemma mti_trap_status_match_from_canonical h s :
  R_machine_csrs (hart_csr h) s ->
  R_privilege h s ->
  hart_priv h = PrivM ->
  bv_bit (csr_mstatus (hart_csr h)) 39 = false ->
  bv_bit (csr_mstatus (hart_csr h)) 38 = false ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  csr_mstatus (hart_csr (mti_hart_after_trap h)) = trap_post_mstatus s.
Proof.
  intros Hcs Hpriv Hmode Hmpv Hgva Hsd_in.
  destruct Hcs as [Hmisa Hms Hmie Hmideleg Hmedeleg Hmtvec Hmepc Hmcause Hmtval].
  unfold R_privilege in Hpriv.
  set (old_ms := csr_mstatus (hart_csr h)).
  assert (Hpriv_s : ST.register_lookup sail_priv_reg_eb s =
      TrapEquivProjection.sail_privilege_of (hart_priv h)).
  { rewrite Hmode. rewrite Hmode in Hpriv.
    cbn [MachineRegisterEquiv.sail_privilege_of
      TrapEquivProjection.sail_privilege_of] in Hpriv |- *.
    exact Hpriv. }
  assert (Hms_s : ST.register_lookup sail_mstatus_reg s = old_ms).
  { unfold old_ms. exact Hms. }
  assert (Hpbits : Sail.privLevel_to_bits
      (TrapEquivProjection.sail_privilege_of (hart_priv h)) =
      priv_to_bv (hart_priv h)).
  { rewrite Hmode. reflexivity. }
  assert (Hvirt : Sail.privLevel_is_virtual
      (TrapEquivProjection.sail_privilege_of (hart_priv h)) = false).
  { rewrite Hmode. reflexivity. }
  assert (Hsd_h : mstatus_sync_sd (take_trap_mstatus_pre old_ms (hart_priv h)) =
    take_trap_mstatus_pre old_ms (hart_priv h)).
  { now apply take_trap_mstatus_pre_preserves_sd. }
  pose proof (sync_post_mstatus_eq_take h s 7 (Z_to_bv 64 0)
    Hmode Hms_s Hpriv_s Hpbits Hvirt Hmpv Hgva Hsd_h) as Hsync.
  assert (Happly : csr_mstatus (hart_csr (mti_hart_after_trap h)) =
      csr_mstatus (hart_csr (trap_body_hart h false 7 (Z_to_bv 64 0)))).
  { unfold mti_hart_after_trap, apply_trap, trap_body_hart.
    rewrite Hmode. cbn [take_trap bump_counters bump_counters_with]. reflexivity. }
  unfold trap_post_mstatus, sync_post_mstatus in Hsync.
  transitivity (csr_mstatus
      (hart_csr (trap_body_hart h false 7 (Z_to_bv 64 0)))).
  - exact Happly.
  - rewrite <- Hsync. reflexivity.
Qed.

Lemma mti_apply_body_status h :
  hart_priv h = PrivM ->
  csr_mstatus (hart_csr (apply_trap h true 7 (Z_to_bv 64 0))) =
  csr_mstatus (hart_csr (trap_body_hart h true 7 (Z_to_bv 64 0))).
Proof.
  intro Hpriv. unfold apply_trap, trap_body_hart.
  destruct (take_trap (hart_csr h) (hart_priv h) (hart_pc h) true 7
    (Z_to_bv 64 0)) as [[p pc] cs].
  cbn [bump_counters bump_counters_with]. reflexivity.
Qed.

Lemma mti_apply_body_mcause h :
  hart_priv h = PrivM ->
  csr_mcause (hart_csr (apply_trap h true 7 (Z_to_bv 64 0))) =
  csr_mcause (hart_csr (trap_body_hart h true 7 (Z_to_bv 64 0))).
Proof.
  intro Hpriv. unfold apply_trap, trap_body_hart.
  destruct (take_trap (hart_csr h) (hart_priv h) (hart_pc h) true 7
    (Z_to_bv 64 0)) as [[p pc] cs].
  cbn [bump_counters bump_counters_with]. reflexivity.
Qed.

Lemma mti_apply_is_waiting_tick h :
  hart_wait h = false ->
  mti_hart_after_trap h =
    tick_waiting_hart (trap_body_hart h true 7 (Z_to_bv 64 0)).
Proof.
  intro Hwait. unfold mti_hart_after_trap, apply_trap,
    tick_waiting_hart, trap_body_hart.
  destruct (take_trap (hart_csr h) (hart_priv h) (hart_pc h) true 7
    (Z_to_bv 64 0)) as [[p pc] cs].
  rewrite Hwait. cbn [set_csr bump_counters bump_counters_with set_counters].
  reflexivity.
Qed.

(** Full Hart relation for the exact generated machine-trap write block.
    This body-level state deliberately excludes the surrounding clock tick;
    the separate counter theorem below states the required matching gate. *)
Theorem mti_trap_fragment_R_hart_body `{FO : FloatOps} h s tr :
  R_hart h s ->
  hart_priv h = PrivM ->
  hart_pc h = sail_pc s ->
  legalize_epc (hart_pc h) = hart_pc h ->
  bv_bit (csr_mstatus (hart_csr h)) 39 = false ->
  bv_bit (csr_mstatus (hart_csr h)) 38 = false ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  sail_run (with_registers reject_effects)
    (trap_machine_write_fragment (hart_pc h)) s tt
    (mti_sail_trap_post s (hart_pc h)) tr ->
  R_hart (trap_body_hart h true 7 (Z_to_bv 64 0))
    (put_sail_pc (mti_sail_trap_post s (hart_pc h))
      (hart_pc (trap_body_hart h true 7 (Z_to_bv 64 0)))).
Proof.
  intros Hh Hpriv Hpc Halign Hmpv Hgva Hsd Hrun.
  set (body := trap_body_hart h true 7 (Z_to_bv 64 0)).
  set (s_post := put_sail_pc (mti_sail_trap_post s (hart_pc h)) (hart_pc body)).
  assert (Hpc' : sail_pc s_post = hart_pc body).
  { unfold s_post. apply sail_pc_put_pc. }
  assert (Hprivs : ST.register_lookup sail_priv_reg_eb s_post =
      sail_privilege_of (hart_priv body)).
  { unfold s_post. rewrite put_sail_pc_lookup_other by discriminate.
    change (ST.register_lookup priv_reg (mti_sail_trap_post s (hart_pc h)) =
      sail_privilege_of (hart_priv body)).
    rewrite (trap_fragment_priv s (hart_pc h)
      (mti_sail_trap_post s (hart_pc h)) tr Hrun).
    unfold body, trap_body_hart, take_trap. rewrite Hpriv. cbn. reflexivity. }
  assert (Hms : ST.register_lookup sail_mstatus_reg s_post =
      csr_mstatus (hart_csr body)).
  { unfold s_post. rewrite put_sail_pc_lookup_other by discriminate.
    change (ST.register_lookup TrapEquivRegisters.mstatus_reg (mti_sail_trap_post s (hart_pc h)) =
      csr_mstatus (hart_csr body)).
    rewrite (trap_fragment_mstatus s (hart_pc h)
      (mti_sail_trap_post s (hart_pc h)) tr Hrun).
    transitivity (csr_mstatus (hart_csr (apply_trap h true 7 (Z_to_bv 64 0)))).
    - symmetry. exact (mti_trap_status_match_from_canonical h s
        (R_hart_machine_csrs h s Hh) (R_hart_privilege h s Hh)
        Hpriv Hmpv Hgva Hsd).
    - apply mti_apply_body_status. exact Hpriv. }
  assert (Hmepc : ST.register_lookup sail_mepc_reg s_post =
      csr_mepc (hart_csr body)).
  { unfold s_post. rewrite put_sail_pc_lookup_other by discriminate.
    change (ST.register_lookup TrapEquivRegisters.mepc_reg (mti_sail_trap_post s (hart_pc h)) =
      csr_mepc (hart_csr body)).
    rewrite (trap_fragment_mepc s (hart_pc h)
      (mti_sail_trap_post s (hart_pc h)) tr Hrun).
    unfold body, trap_body_hart, take_trap. rewrite Hpriv. cbn. rewrite Halign.
    reflexivity. }
  assert (Hmcause : ST.register_lookup sail_mcause_reg s_post =
      csr_mcause (hart_csr body)).
  { unfold s_post. rewrite put_sail_pc_lookup_other by discriminate.
    transitivity (csr_mcause (hart_csr (apply_trap h true 7 (Z_to_bv 64 0)))).
    - replace (Z_to_bv 64 0) with (MachineWord.zeros 64) by (apply bv_eq; reflexivity).
      exact (trap_fragment_mti_mcause_agrees h s (hart_pc h)
        (mti_sail_trap_post s (hart_pc h)) tr Hpriv Hrun).
    - apply mti_apply_body_mcause. exact Hpriv. }
  assert (Hmtval : ST.register_lookup sail_mtval_reg s_post =
      csr_mtval (hart_csr body)).
  { unfold s_post. rewrite put_sail_pc_lookup_other by discriminate.
    change (ST.register_lookup TrapEquivRegisters.mtval_reg (mti_sail_trap_post s (hart_pc h)) =
      csr_mtval (hart_csr body)).
    rewrite (trap_fragment_mtval s (hart_pc h)
      (mti_sail_trap_post s (hart_pc h)) tr Hrun).
    unfold body, trap_body_hart, take_trap. rewrite Hpriv. cbn. apply bv_eq. reflexivity. }
  eapply R_hart_trap_body_with_cause with (is_irq := true) (code := 7)
    (tval := Z_to_bv 64 0) (s_trap := s_post); eauto.
  intros q Hmc Hms' Hme Hmt Hmt2 Hmi Hp Hpcq.
  unfold s_post. rewrite put_sail_pc_lookup_other by exact Hpcq.
  rewrite (trap_machine_write_fragment_post_state s (hart_pc h)
    (mti_sail_trap_post s (hart_pc h)) tr Hrun).
  unfold mti_sail_trap_post, trap_machine_post_state.
  repeat rewrite register_lookup_set_other by (apply register_beq_false_of_neq; assumption).
  reflexivity.
Qed.

(** Lift the body relation through the matching cycle tick. This is the
    checked Bare machine MTI profile's full-state result. The destination
    mcycle privilege filter must be clear so both implementations count the
    same cycle; [R_hart_waiting_tick] carries that gate through every Hart
    component, not only the counter projection. *)
Theorem mti_trap_fragment_R_hart_after_tick `{FO : FloatOps} h s tr :
  R_hart h s ->
  hart_priv h = PrivM ->
  hart_pc h = sail_pc s ->
  hart_wait h = false ->
  legalize_epc (hart_pc h) = hart_pc h ->
  bv_bit (csr_mstatus (hart_csr h)) 39 = false ->
  bv_bit (csr_mstatus (hart_csr h)) 38 = false ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  sail_run (with_registers reject_effects)
    (trap_machine_write_fragment (hart_pc h)) s tt
    (mti_sail_trap_post s (hart_pc h)) tr ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg)
      (put_sail_pc (mti_sail_trap_post s (hart_pc h))
        (hart_pc (mti_hart_after_trap h))))
    (ST.register_lookup ClockBridge.sail_priv_reg
      (put_sail_pc (mti_sail_trap_post s (hart_pc h))
        (hart_pc (mti_hart_after_trap h)))) = ('b"0") ->
  R_hart (mti_hart_after_trap h)
    (tick_clock_state
      (put_sail_pc (mti_sail_trap_post s (hart_pc h))
        (hart_pc (mti_hart_after_trap h)))).
Proof.
  intros Hh Hpriv Hpc Hwait Halign Hmpv Hgva Hsd Hrun Hfilter.
  rewrite mti_apply_is_waiting_tick by exact Hwait.
  apply R_hart_waiting_tick.
  - eapply mti_trap_fragment_R_hart_body; eassumption.
  - rewrite mti_apply_is_waiting_tick in Hfilter by exact Hwait. exact Hfilter.
Qed.

(* R_hart observes the committed PC and the cleared event. The generated
   postlude's order of writes to different registers is immaterial. *)
Lemma R_hart_nonretiring_pc_commit h s dest :
  R_hart h (put_sail_pc s dest) ->
  R_hart h (interrupt_try_step_state (put_sail_nextpc s dest)).
Proof.
  intro Hpc.
  pose proof (R_hart_put_sail_nextpc _ _ dest Hpc) as Hcommitted.
  eapply R_hart_frame_tlb; [exact Hcommitted |].
  intros r _. unfold interrupt_try_step_state. rewrite sail_nextpc_put_nextpc.
  destruct (ST.register_beq r SailPostlude.sail_written_event_index_reg) eqn:Hev.
  { apply register_beq_true_eq in Hev. subst r.
    rewrite sail_postlude_dispatch_state_event_index.
    symmetry. exact (R_hart_no_event_index _ _ Hcommitted). }
  rewrite sail_postlude_dispatch_lookup_other by exact Hev.
  unfold put_sail_pc, put_sail_nextpc.
  destruct (ST.register_beq r sail_pc_reg) eqn:Hpc_reg.
  { apply register_beq_true_eq in Hpc_reg. subst r.
    rewrite register_lookup_set_same, register_lookup_set_other by reflexivity.
    symmetry. apply register_lookup_set_same. }
  destruct (ST.register_beq r sail_nextpc_reg) eqn:Hnext_reg.
  { apply register_beq_true_eq in Hnext_reg. subst r.
    rewrite register_lookup_set_other by reflexivity.
    rewrite !register_lookup_set_same. reflexivity. }
  repeat rewrite register_lookup_set_other by assumption.
  reflexivity.
Qed.

(** The generated machine MTI macro and relational VM interrupt macro
    preserve the entire architectural relation in the timer profile. *)
Theorem paired_mti_macro_R_hart `{FO : FloatOps} cfg irqs mtime h s ram
    base size step_no exit_wait :
  mti_boundary_profile h s irqs ->
  R_hart h s ->
  (bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 0 \/
   bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 1 \/
   Sail.tvec_addr (csr_mtvec (hart_csr h)) mcause_mti =
     Some (hart_pc (mti_hart_after_trap h))) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  bv_bit (csr_mstatus (hart_csr h)) 39 = false ->
  bv_bit (csr_mstatus (hart_csr h)) 38 = false ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s) ST.Machine = ('b"0") ->
  exists s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram nil
      (mti_hart_after_trap h) ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    R_hart (mti_hart_after_trap h) s'.
Proof.
  intros Hp Hrel Hvector Hlegal Hmpv Hgva Hsd Hfilter.
  pose proof (rh_pc _ _ Hrel) as Hpc.
  destruct (paired_mti_macro_exact cfg irqs mtime h s ram base size step_no exit_wait
    Hp Hpc (R_hart_no_trigger_index _ _ Hrel) Hvector Hlegal)
    as (s' & s_trap & tr & tr_writes & Hvm & Hsail & Hstate & Htrap & Hrun & _).
  exists s', tr. split; [exact Hvm |]. split; [exact Hsail |].
  set (s_body := sample_retirement_state (mti_post_update s)) in *.
  change (R_pc h s) in Hpc.
  assert (Hbody : R_hart h s_body).
  { unfold s_body, mti_post_update. apply R_hart_sample_retirement.
    now apply R_hart_set_mip. }
  pose proof (mti_machine _ _ _ Hp) as Hmachine.
  pose proof (mti_not_waiting _ _ _ Hp) as Hwait.
  assert (Hbody_pc : hart_pc h = sail_pc s_body) by exact (rh_pc _ _ Hbody).
  assert (Hfragment :
    R_hart (trap_body_hart h true 7 (Z_to_bv 64 0))
      (put_sail_pc s_trap (hart_pc (trap_body_hart h true 7 (Z_to_bv 64 0))))).
  { rewrite Htrap.
    apply (mti_trap_fragment_R_hart_body h s_body tr_writes Hbody Hmachine
      Hbody_pc Hlegal Hmpv Hgva Hsd).
    unfold mti_sail_trap_post. now rewrite <- Htrap. }
  change (s' = tick_clock_state
    (interrupt_try_step_state (put_sail_nextpc s_trap (hart_pc (mti_hart_after_trap h)))))
    in Hstate.
  rewrite Hstate, mti_apply_is_waiting_tick by exact Hwait.
  cbn [tick_waiting_hart set_csr hart_pc].
  apply R_hart_waiting_tick.
  - now apply R_hart_nonretiring_pc_commit.
  - unfold interrupt_try_step_state, put_sail_pc, put_sail_nextpc.
    rewrite !sail_postlude_dispatch_lookup_other by reflexivity.
    rewrite !register_lookup_set_other by reflexivity.
    rewrite Htrap, trap_machine_post_state_priv.
    unfold trap_machine_post_state.
    repeat rewrite register_lookup_set_other by reflexivity.
    unfold s_body, mti_post_update.
    rewrite sample_retirement_lookup_other, register_lookup_set_other by reflexivity.
    exact Hfilter.
Qed.

Lemma timer_profile_selects_mti h s irqs mtime :
  mti_boundary_profile h s irqs ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = Some IrqMTimer.
Proof.
  intro H. rewrite (mti_machine _ _ _ H).
  apply timer_pending_selects_mti.
  - exact (mti_global_mie _ _ _ H).
  - rewrite (mti_timer_pin _ _ _ H). exact (mti_expiry _ _ _ H).
  - exact (mti_mie7 _ _ _ H).
  - exact (mti_no_meip _ _ _ H).
  - exact (mti_no_msip _ _ _ H).
  - rewrite (mti_no_delegate _ _ _ H). reflexivity.
  - rewrite (mti_no_delegate _ _ _ H). reflexivity.
  - rewrite (mti_no_delegate _ _ _ H). reflexivity.
Qed.

Lemma interrupt_macro_unique {FO : FloatOps} {B : Type} (bus : BusSlaveRel B)
    cfg irqs mtime h b ts h' b' irq :
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = Some irq ->
  hart_seq_macro_step cfg irqs mtime bus h b ts h' b' ->
  ts = nil /\ h' = apply_trap h true (interrupt_code irq) (Z_to_bv 64 0) /\ b' = b.
Proof.
  intros Hactive Hsel Hmacro.
  inversion Hmacro as [h0 b0 ev h1 b1 b2 Hempty Haction Hbus Hdrain]; subst.
  inversion Haction; subst.
  - match goal with
    | Hstep : hart_step_with_translation _ _ _ _ _ (HBus _) _ |- _ =>
        inversion Hstep; subst; congruence
    end.
  - replace irq0 with irq in * by congruence.
    cbn [hart_event_txns] in Hbus |- *. inversion Hbus; subst.
    rewrite hart_sbuf_apply_trap, Hempty in Hdrain |- *.
    inversion Hdrain; subst.
    rewrite set_sbuf_nil_of_empty; [auto | now rewrite hart_sbuf_apply_trap].
  - congruence.
Qed.

Theorem paired_mti_macro_bidirectional `{FO : FloatOps} cfg irqs mtime h s ram
    base size step_no exit_wait :
  mti_boundary_profile h s irqs ->
  R_hart h s ->
  (bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 0 \/
   bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 1 \/
   Sail.tvec_addr (csr_mtvec (hart_csr h)) mcause_mti =
     Some (hart_pc (mti_hart_after_trap h))) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  bv_bit (csr_mstatus (hart_csr h)) 39 = false ->
  bv_bit (csr_mstatus (hart_csr h)) 38 = false ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s) ST.Machine = ('b"0") ->
  exists s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram nil
      (mti_hart_after_trap h) ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    R_hart (mti_hart_after_trap h) s' /\
    (forall ts h' ram',
      hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram ts h' ram' ->
      ts = nil /\ h' = mti_hart_after_trap h /\ ram' = ram) /\
    (forall waiting sb rb tb,
      sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
        step_no exit_wait (fun _ => true) s ram waiting sb rb tb ->
      waiting = false /\ sb = s' /\ rb = ram /\ tb = tr).
Proof.
  intros Hp Hrel Hvector Hlegal Hmpv Hgva Hsd Hfilter.
  destruct (paired_mti_macro_R_hart cfg irqs mtime h s ram base size step_no exit_wait
    Hp Hrel Hvector Hlegal Hmpv Hgva Hsd Hfilter) as (s' & tr & Hvm & Hsail & Hrel').
  exists s', tr. split; [exact Hvm |]. split; [exact Hsail |].
  split; [exact Hrel' |]. split.
  - intros ts h' ram' Hstep.
    exact (interrupt_macro_unique _ _ _ _ _ _ _ _ _ IrqMTimer
      (mti_not_waiting _ _ _ Hp) (timer_profile_selects_mti _ _ _ _ Hp) Hstep).
  - intros waiting sb rb tb Hstep.
    exact (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hstep Hsail).
Qed.
