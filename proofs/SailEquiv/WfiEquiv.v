From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast FloatOps CSR Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro XRegBridge PCBridge ClockBridge
  SailPostlude TryStepSuccess SailIrqUpdate.

Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* WFI entry: the actual generated Sail body and the handwritten step. *)
(*                                                                    *)
(* This file deliberately stops before interrupt selection: the Sail  *)
(* run of [run_hart_active] is an explicit premise, exactly as in      *)
(* [ActiveOpImm.v] and [TryStepSuccess.v].  The only new work is the   *)
(* WFI-specific outcome (Enter_Wait / HART_WAITING) and its comparison *)
(* with [Step_WFI] / [Step_WfiWake].                                   *)
(* ------------------------------------------------------------------ *)

Module SI := ST.Interface.

(* The wake gate depends on individually enabled pending interrupts,
   not the current privilege's global interrupt-enable bit. *)
Lemma sail_should_wake_agrees fallback s cs irqs mtime tr :
  sail_run (with_registers fallback) (Sail.read_mip ST.IncludePlatformInterrupts)
    s (get_mip cs irqs mtime) s tr ->
  ST.register_lookup SailIrqUpdate.r_mie s = csr_mie cs ->
  exists tr', sail_run (with_registers fallback) (Sail.shouldWakeForInterrupt tt)
    s (negb (bool_decide (pending_interrupts cs irqs mtime = Z_to_bv 64 0))) s tr'.
Proof.
  intros Hmip Hmie.
  destruct (sail_read_reg_runs fallback s SailIrqUpdate.r_mie) as [tm Hread].
  unfold Sail.shouldWakeForInterrupt.
  eexists. eapply sail_run_bind; [exact Hmip |].
  eapply sail_run_bind; [exact Hread |].
  cbn beta. rewrite Hmie.
  replace (Sail.zeros' 64) with (Z_to_bv 64 0) by (apply bv_eq; reflexivity).
  assert (Htest : @neq_vec 64 (@and_vec 64 (get_mip cs irqs mtime) (csr_mie cs))
      (Z_to_bv 64 0) =
    negb (bool_decide (pending_interrupts cs irqs mtime = Z_to_bv 64 0))).
  { reflexivity. }
  rewrite Htest. constructor.
Qed.

(* ------------------------------------------------------------------ *)
(* Handwritten side: active WFI entering the wait state.               *)
(* ------------------------------------------------------------------ *)

Section Vm.
Context `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64).

Definition vm_wfi_enter_wait (h : HartState) (len : Z)
    (tlb1 : TlbState) (ic1 : ICacheState) : HartState :=
  set_wait (retire_to (set_icache (set_tlb h tlb1) ic1)
    (bv_add_Z (hart_pc h) len)) true.

(* Keep the generated [enter_wait] expression in the conclusion so that
   [Step_WFI] applies definitionally; the no-pending corollary below
   rewrites it to [true]. *)
Lemma step_wfi_enter_wait_expr h txns len raw tlb1 ic1
    (Hwait : hart_wait h = false)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None)
    (Hfetch : fetch_instr cfg h txns (FetchOk len raw (Some I_WFI) tlb1 ic1))
    (Hpriv : hart_priv h = PrivM) :
  hart_step cfg irqs mtime h (HBus txns)
    (set_wait (retire_to (set_icache (set_tlb h tlb1) ic1)
      (bv_add_Z (hart_pc h) len))
      (negb (cfg_wfi_is_nop cfg) &&
       bool_decide (pending_interrupts (hart_csr h) irqs mtime = Z_to_bv 64 0))).
Proof.
  eapply Step_WFI.
  - exact Hwait.
  - exact Hsel.
  - exact Hfetch.
  - left; exact Hpriv.
Qed.

(* No-pending entry: the handwritten model retires WFI and sets wait. *)
Theorem step_wfi_no_pending h txns len raw tlb1 ic1
    (Hwait : hart_wait h = false)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None)
    (Hfetch : fetch_instr cfg h txns (FetchOk len raw (Some I_WFI) tlb1 ic1))
    (Hpriv : hart_priv h = PrivM)
    (Hnop : cfg_wfi_is_nop cfg = false)
    (Hpend : pending_interrupts (hart_csr h) irqs mtime = Z_to_bv 64 0) :
  hart_step cfg irqs mtime h (HBus txns)
    (vm_wfi_enter_wait h len tlb1 ic1).
Proof.
  assert (Henter : (negb (cfg_wfi_is_nop cfg) &&
      bool_decide (pending_interrupts (hart_csr h) irqs mtime = Z_to_bv 64 0)) = true).
  { rewrite Hnop.
    rewrite (proj2 (bool_decide_eq_true
      (pending_interrupts (hart_csr h) irqs mtime = Z_to_bv 64 0)) Hpend).
    reflexivity. }
  unfold vm_wfi_enter_wait.
  rewrite <- Henter.
  exact (step_wfi_enter_wait_expr h txns len raw tlb1 ic1
    Hwait Hsel Hfetch Hpriv).
Qed.

(* The fields that the handwritten WFI entry changes.  In particular the
   PC has already advanced and [bump_counters true] has already run; this
   is the timing difference discussed at the end of the file. *)
Lemma vm_wfi_enter_wait_fields h len tlb1 ic1 :
  hart_wait (vm_wfi_enter_wait h len tlb1 ic1) = true /\
  hart_pc (vm_wfi_enter_wait h len tlb1 ic1) = bv_add_Z (hart_pc h) len /\
  hart_priv (vm_wfi_enter_wait h len tlb1 ic1) = hart_priv h /\
  hart_xregs (vm_wfi_enter_wait h len tlb1 ic1) = hart_xregs h /\
  hart_fregs (vm_wfi_enter_wait h len tlb1 ic1) = hart_fregs h /\
  hart_csr (vm_wfi_enter_wait h len tlb1 ic1) = bump_counters true (hart_csr h) /\
  hart_sbuf (vm_wfi_enter_wait h len tlb1 ic1) = hart_sbuf h /\
  hart_tlb (vm_wfi_enter_wait h len tlb1 ic1) = tlb1 /\
  hart_icache (vm_wfi_enter_wait h len tlb1 ic1) = ic1.
Proof. repeat split; reflexivity. Qed.

(* Wake only clears the wait flag.  This is the narrow, IRQ-selection-free
   part of [Step_WfiWake]: the caller supplies the arbitrated premises. *)
Lemma step_wfi_wake_exact h
    (Hwait : hart_wait h = true)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None)
    (Hpending : pending_interrupts (hart_csr h) irqs mtime <> Z_to_bv 64 0) :
  hart_step cfg irqs mtime h HInternal (set_wait h false).
Proof.
  eapply Step_WfiWake; assumption.
Qed.

Lemma step_wfi_wake_fields h
    (Hwait : hart_wait h = true)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None)
    (Hpending : pending_interrupts (hart_csr h) irqs mtime <> Z_to_bv 64 0) :
  hart_wait (set_wait h false) = false /\
  hart_pc (set_wait h false) = hart_pc h /\
  hart_priv (set_wait h false) = hart_priv h /\
  hart_xregs (set_wait h false) = hart_xregs h /\
  hart_csr (set_wait h false) = hart_csr h /\
  hart_sbuf (set_wait h false) = hart_sbuf h /\
  hart_tlb (set_wait h false) = hart_tlb h /\
  hart_icache (set_wait h false) = hart_icache h.
Proof. repeat split; reflexivity. Qed.

(* Supervisor-mode WFI with mstatus.TW=1 is an illegal-instruction trap on
   the handwritten side.  This is the branch that disagrees with the
   generated Sail [execute_WFI]; see [wfi_supervisor_tw_mismatch] below. *)
Lemma step_wfi_fault_supervisor_tw h txns len raw tlb1 ic1
    (Hwait : hart_wait h = false)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None)
    (Hfetch : fetch_instr cfg h txns (FetchOk len raw (Some I_WFI) tlb1 ic1))
    (Hpriv : hart_priv h = PrivS)
    (HTW : bv_bit (csr_mstatus (hart_csr h)) mstatus_TW_bit = true) :
  hart_step cfg irqs mtime h (HBus txns)
    (apply_trap (set_icache (set_tlb h tlb1) ic1) false
      (exception_code ExcIllegalInstr) (zext64 raw)).
Proof.
  eapply Step_WFIFault.
  - exact Hwait.
  - exact Hsel.
  - exact Hfetch.
  - right; split; assumption.
Qed.

End Vm.

(* ------------------------------------------------------------------ *)
(* Sail side: the generated [execute_WFI] body.                        *)
(* ------------------------------------------------------------------ *)

Definition sail_priv_reg_wfi : ST.register := ST.R_Privilege ST.cur_privilege.

Lemma sail_execute_WFI_machine_runs fallback s
    (Hpriv : ST.register_lookup sail_priv_reg_wfi s = ST.Machine) :
  exists tr, sail_run (with_registers fallback) (Sail.execute_WFI tt)
    s (ST.Enter_Wait ST.WAIT_WFI) s tr.
Proof.
  eexists. eapply run_sail_sound with (fuel := 3%nat).
  unfold Sail.execute_WFI.
  cbn [run_sail with_registers ST.Defs.bind ST.Interface.iMon_bind
       ST.Defs.read_reg ST.returnM ST.Defs.returnm].
  unfold sail_priv_reg_wfi in Hpriv.
  rewrite Hpriv.
  reflexivity.
Qed.

(* This is the actual generated Supervisor branch: it returns Enter_Wait
   without consulting mstatus.TW. *)
Lemma sail_execute_WFI_supervisor_runs fallback s
    (Hpriv : ST.register_lookup sail_priv_reg_wfi s = ST.Supervisor) :
  exists tr, sail_run (with_registers fallback) (Sail.execute_WFI tt)
    s (ST.Enter_Wait ST.WAIT_WFI) s tr.
Proof.
  eexists. eapply run_sail_sound with (fuel := 3%nat).
  unfold Sail.execute_WFI.
  cbn [run_sail with_registers ST.Defs.bind ST.Interface.iMon_bind
       ST.Defs.read_reg ST.returnM ST.Defs.returnm].
  unfold sail_priv_reg_wfi in Hpriv.
  rewrite Hpriv.
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Sail try_step: the Enter_Wait branch parks the hart.                *)
(* ------------------------------------------------------------------ *)

Local Lemma lift_register_fragment_wfi {B}
    (fallback : effect_handler_on (ST.regstate * B))
    b A (m : ST.M A) s v s' tr :
  sail_run (with_registers reject_effects) m s v s' tr ->
  sail_run (with_registers_and_bus fallback) m (s, b) v (s', b) tr.
Proof.
  apply (sail_run_embed _ _ (fun sr => (sr, b))).
  intros U oc p a p' H. destruct oc; cbn [with_registers reject_effects] in H;
    try discriminate; inversion H; reflexivity.
Qed.

Definition sail_wfi_wait_state (s : ST.regstate) (info : ST.instr_info) : ST.regstate :=
  ST.register_set SailPostlude.sail_hart_state_reg
    (ST.HART_WAITING (ST.WAIT_WFI, info)) s.

(* The real generated [try_step] after a WFI body that returned Enter_Wait.
   It writes HART_WAITING and returns true.  In particular it does *not*
   run [tick_pc], the counter suffix, or the event/trigger postlude. *)
Theorem sail_try_step_enter_wfi_wait_from_body {B}
    (fallback : effect_handler_on (ST.regstate * B))
    step_no exit_wait s b s_irq b_irq s_body b_body info ti tb :
  sail_run (with_registers_and_bus fallback) (Sail.update_mip tt)
    (s, b) tt (s_irq, b_irq) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run (with_registers_and_bus fallback) (Sail.run_hart_active step_no)
    (sample_retirement_state s_irq, b_irq)
    (ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI, info)) (s_body, b_body) tb ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt ->
  exists tr, sail_run (with_registers_and_bus fallback)
    (Sail.try_step step_no exit_wait) (s, b) true
    (sail_wfi_wait_state s_body info, b_body) tr.
Proof.
  intros Hirq Hactive Hbody Hafter.
  destruct (SailPostlude.sail_read_reg_runs reject_effects s_irq
    ClockBridge.sail_priv_reg) as [tp Hp].
  destruct (sail_retire_gate_runs reject_effects s_irq
    (ST.register_lookup ClockBridge.sail_priv_reg s_irq)) as [tg Hg].
  set (s_sample := sample_retirement_state s_irq) in *.
  assert (Hactive_sample : ST.register_lookup SailPostlude.sail_hart_state_reg s_sample =
    ST.HART_ACTIVE tt).
  { unfold s_sample. now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (SailPostlude.sail_read_reg_runs reject_effects s_sample
    SailPostlude.sail_hart_state_reg) as [th Hh].
  eexists. unfold Sail.try_step, Sail.ext_pre_step_hook; cbn beta iota zeta.
  eapply sail_run_bind.
  { eapply sail_run_bind;
      [exact Hirq | exact (lift_register_fragment_wfi fallback b_irq _ _ _ _ _ _ Hp)]. }
  eapply sail_run_bind;
    [exact (lift_register_fragment_wfi fallback b_irq _ _ _ _ _ _ Hg) |].
  eapply sail_run_bind.
  { eapply sail_run_bind;
      [|exact (lift_register_fragment_wfi fallback b_irq _ _ _ _ _ _ Hh)].
    econstructor; [reflexivity | constructor]. }
  rewrite Hactive_sample.
  eapply sail_run_bind; [exact Hbody |].
  cbn beta iota zeta.
  cbn [Sail.wait_is_nop Sail.get_config_print_instr].
  unfold sail_wfi_wait_state.
  eapply run_sail_sound with (fuel := 8%nat).
  cbn [run_sail with_registers_and_bus ST.Defs.bind ST.Defs.bind0
       ST.Interface.iMon_bind ST.Defs.returnm ST.returnM
       ST.Defs.read_reg ST.Defs.write_reg
       Sail.get_config_print_instr Sail.wait_is_nop].
  rewrite register_lookup_set_same.
  cbn beta iota zeta.
  reflexivity.
Qed.

Lemma sail_wfi_wait_state_hart s info :
  ST.register_lookup SailPostlude.sail_hart_state_reg
    (sail_wfi_wait_state s info) = ST.HART_WAITING (ST.WAIT_WFI, info).
Proof. unfold sail_wfi_wait_state. apply register_lookup_set_same. Qed.

Lemma sail_wfi_wait_state_pc s info :
  ST.register_lookup PCBridge.sail_pc_reg (sail_wfi_wait_state s info) =
  ST.register_lookup PCBridge.sail_pc_reg s.
Proof.
  unfold sail_wfi_wait_state.
  apply (register_lookup_set_other SailPostlude.sail_hart_state_reg
    PCBridge.sail_pc_reg (ST.HART_WAITING (ST.WAIT_WFI, info)) s).
  reflexivity.
Qed.

(* A small word fact used to state the PC timing disagreement below. *)
Lemma bv_add_Z_neq_self (x : word64) z
    (Hzpos : 0 < z) (Hzlt : z < bv_modulus 64) :
  bv_add_Z x z <> x.
Proof.
  intro H. apply (f_equal bv_unsigned) in H.
  rewrite bv_add_Z_unsigned in H.
  unfold bv_wrap, bv_modulus in H.
  pose proof (bv_unsigned_in_range 64 x) as Hx.
  set (M := 2 ^ 64) in *.
  change (2 ^ Z.of_N 64) with M in H.
  change (bv_modulus 64) with M in Hzlt, Hx.
  pose proof (Z.mod_eq (bv_unsigned x + z) M ltac:(lia)) as Hmod.
  rewrite Hmod in H.
  set (q := (bv_unsigned x + z) / M) in *.
  assert (HzM : z = M * q) by lia.
  assert (Hq : q = 0).
  { assert (Hdiv : z / M = q).
    { rewrite HzM. replace (M * q) with (q * M) by ring.
      apply Z.div_mul. lia. }
    rewrite (Z.div_small z M) in Hdiv by lia. lia. }
  subst q. cbn in HzM. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* A checked no-pending WFI-entry agreement, and the source mismatch.  *)
(* ------------------------------------------------------------------ *)

(* Both sides enter a wait state from the same explicit scheduling
   premises.  The relation here is intentionally only "the hart is
   waiting"; it does not claim PC/counter agreement at this instant. *)
Theorem wfi_no_pending_enters_wait_both
    `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    {B} (fallback : effect_handler_on (ST.regstate * B))
    step_no exit_wait h txns len raw tlb1 ic1 s b s_irq b_irq s_body b_body info ti tb
    (Hwait : hart_wait h = false)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None)
    (Hfetch : fetch_instr cfg h txns (FetchOk len raw (Some I_WFI) tlb1 ic1))
    (Hpriv : hart_priv h = PrivM)
    (Hnop : cfg_wfi_is_nop cfg = false)
    (Hpend : pending_interrupts (hart_csr h) irqs mtime = Z_to_bv 64 0)
    (Hirq : sail_run (with_registers_and_bus fallback) (Sail.update_mip tt)
      (s, b) tt (s_irq, b_irq) ti)
    (Hactive : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq =
      ST.HART_ACTIVE tt)
    (Hbody : sail_run (with_registers_and_bus fallback) (Sail.run_hart_active step_no)
      (sample_retirement_state s_irq, b_irq)
      (ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI, info)) (s_body, b_body) tb)
    (Hafter : ST.register_lookup SailPostlude.sail_hart_state_reg s_body =
      ST.HART_ACTIVE tt) :
  hart_step cfg irqs mtime h (HBus txns) (vm_wfi_enter_wait h len tlb1 ic1) /\
  (exists tr, sail_run (with_registers_and_bus fallback)
     (Sail.try_step step_no exit_wait) (s, b) true
     (sail_wfi_wait_state s_body info, b_body) tr).
Proof.
  split.
  - exact (step_wfi_no_pending cfg irqs mtime h txns len raw tlb1 ic1
      Hwait Hsel Hfetch Hpriv Hnop Hpend).
  - exact (sail_try_step_enter_wfi_wait_from_body fallback step_no exit_wait
      s b s_irq b_irq s_body b_body info ti tb
      Hirq Hactive Hbody Hafter).
Qed.

(* Entry-phase difference: Sail returns WAIT_WFI here and consults
   Supervisor TW on the forced-exit path of [run_hart_waiting].
   The handwritten model takes the TW fault immediately. *)
Theorem wfi_supervisor_tw_mismatch
    `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    fallback h txns len raw tlb1 ic1 s
    (Hwait : hart_wait h = false)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None)
    (Hfetch : fetch_instr cfg h txns (FetchOk len raw (Some I_WFI) tlb1 ic1))
    (Hpriv : hart_priv h = PrivS)
    (HTW : bv_bit (csr_mstatus (hart_csr h)) mstatus_TW_bit = true)
    (Hsail : ST.register_lookup sail_priv_reg_wfi s = ST.Supervisor) :
  hart_step cfg irqs mtime h (HBus txns)
    (apply_trap (set_icache (set_tlb h tlb1) ic1) false
      (exception_code ExcIllegalInstr) (zext64 raw)) /\
  (exists tr, sail_run (with_registers fallback) (Sail.execute_WFI tt)
     s (ST.Enter_Wait ST.WAIT_WFI) s tr).
Proof.
  split.
  - exact (step_wfi_fault_supervisor_tw cfg irqs mtime h txns len raw tlb1 ic1
      Hwait Hsel Hfetch Hpriv HTW).
  - exact (sail_execute_WFI_supervisor_runs fallback s Hsail).
Qed.

(* Checked timing consequence for the no-pending entry above: Sail leaves
   the architectural PC at the WFI instruction (PC is committed only after
   a later wake/tick), whereas [Step_WFI] has already advanced it. *)
Theorem wfi_no_pending_timing_mismatch
    `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    {B} (fallback : effect_handler_on (ST.regstate * B))
    step_no exit_wait h txns len raw tlb1 ic1 s b s_irq b_irq s_body b_body info ti tb
    (Hwait : hart_wait h = false)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None)
    (Hfetch : fetch_instr cfg h txns (FetchOk len raw (Some I_WFI) tlb1 ic1))
    (Hpriv : hart_priv h = PrivM)
    (Hnop : cfg_wfi_is_nop cfg = false)
    (Hpend : pending_interrupts (hart_csr h) irqs mtime = Z_to_bv 64 0)
    (Hirq : sail_run (with_registers_and_bus fallback) (Sail.update_mip tt)
      (s, b) tt (s_irq, b_irq) ti)
    (Hactive : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq =
      ST.HART_ACTIVE tt)
    (Hbody : sail_run (with_registers_and_bus fallback) (Sail.run_hart_active step_no)
      (sample_retirement_state s_irq, b_irq)
      (ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI, info)) (s_body, b_body) tb)
    (Hafter : ST.register_lookup SailPostlude.sail_hart_state_reg s_body =
      ST.HART_ACTIVE tt) :
  hart_pc (vm_wfi_enter_wait h len tlb1 ic1) = bv_add_Z (hart_pc h) len /\
  (exists tr, sail_run (with_registers_and_bus fallback)
     (Sail.try_step step_no exit_wait) (s, b) true
     (sail_wfi_wait_state s_body info, b_body) tr /\
   ST.register_lookup PCBridge.sail_pc_reg
     (sail_wfi_wait_state s_body info) = ST.register_lookup PCBridge.sail_pc_reg s_body).
Proof.
  split.
  - apply vm_wfi_enter_wait_fields.
  - destruct (sail_try_step_enter_wfi_wait_from_body fallback step_no exit_wait
      s b s_irq b_irq s_body b_body info ti tb
      Hirq Hactive Hbody Hafter) as [tr Hrun].
    exists tr. split; [exact Hrun | apply sail_wfi_wait_state_pc].
Qed.

(* The timing difference as a checked inequality, not just a comment:
   under [R_pc] the handwritten state has advanced by [len] while the
   Sail state is still parked on the WFI instruction. *)
Corollary wfi_no_pending_pc_disagrees
    `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    {B} (fallback : effect_handler_on (ST.regstate * B))
    (step_no : Z) (exit_wait : bool) h txns len raw tlb1 ic1 s b s_irq b_irq s_body b_body info ti tb
    (Hwait : hart_wait h = false)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None)
    (Hfetch : fetch_instr cfg h txns (FetchOk len raw (Some I_WFI) tlb1 ic1))
    (Hpriv : hart_priv h = PrivM)
    (Hnop : cfg_wfi_is_nop cfg = false)
    (Hpend : pending_interrupts (hart_csr h) irqs mtime = Z_to_bv 64 0)
    (Hirq : sail_run (with_registers_and_bus fallback) (Sail.update_mip tt)
      (s, b) tt (s_irq, b_irq) ti)
    (Hactive : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq =
      ST.HART_ACTIVE tt)
    (Hbody : sail_run (with_registers_and_bus fallback) (Sail.run_hart_active step_no)
      (sample_retirement_state s_irq, b_irq)
      (ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI, info)) (s_body, b_body) tb)
    (Hafter : ST.register_lookup SailPostlude.sail_hart_state_reg s_body =
      ST.HART_ACTIVE tt)
    (Hpc : PCBridge.R_pc h s_body)
    (Hlenpos : 0 < len) (Hlenlt : len < bv_modulus 64) :
  hart_pc (vm_wfi_enter_wait h len tlb1 ic1) <>
  ST.register_lookup PCBridge.sail_pc_reg (sail_wfi_wait_state s_body info).
Proof.
  destruct (wfi_no_pending_timing_mismatch cfg irqs mtime fallback
    step_no exit_wait h txns len raw tlb1 ic1 s b s_irq b_irq s_body b_body
    info ti tb Hwait Hsel Hfetch Hpriv Hnop Hpend Hirq Hactive Hbody Hafter)
    as [Hpcvm [tr [Hrun Hpcsail]]].
  rewrite Hpcvm, Hpcsail, <- Hpc.
  apply bv_add_Z_neq_self; assumption.
Qed.
