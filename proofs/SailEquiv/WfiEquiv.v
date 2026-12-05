From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable list bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast Decode FloatOps CSR Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro XRegBridge PCBridge ClockBridge
  SailPostlude TryStepSuccess SailIrqUpdate.

Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* WFI entry and wait: generated Sail outcomes and current Hart rules. *)
(* The active instruction run is an explicit premise, while this file  *)
(* records the handwritten entry, wake, and user fault consequences.    *)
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

(* Active M/S WFI parks in place and charges its entry cycle without retirement. *)
Lemma step_wfi_enters_wait h txns len raw tlb1 ic1
    (Hwait : hart_wait h = false)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None)
    (Hfetch : fetch_instr cfg h txns (FetchOk len raw (Some I_WFI) tlb1 ic1))
    (Hpriv : hart_priv h = PrivM \/ hart_priv h = PrivS)
    (Hnop : cfg_wfi_is_nop cfg = false) :
  hart_step cfg irqs mtime h (HBus txns)
    (set_wait (tick_waiting_hart (set_icache (set_tlb h tlb1) ic1)) true).
Proof.
  replace (set_wait (tick_waiting_hart (set_icache (set_tlb h tlb1) ic1)) true)
    with (enter_wfi cfg (set_icache (set_tlb h tlb1) ic1) len)
    by (unfold enter_wfi; rewrite Hnop; reflexivity).
  eapply Step_WFI; eassumption.
Qed.

Lemma step_wfi_entry_fields h tlb1 ic1
    (Hnop : cfg_wfi_is_nop cfg = false) :
  hart_wait (enter_wfi cfg (set_icache (set_tlb h tlb1) ic1) 4) = true /\
  hart_pc (enter_wfi cfg (set_icache (set_tlb h tlb1) ic1) 4) = hart_pc h /\
  csr_minstret (hart_csr (enter_wfi cfg (set_icache (set_tlb h tlb1) ic1) 4)) =
    csr_minstret (hart_csr h).
Proof.
  unfold enter_wfi. rewrite Hnop. unfold set_wait, tick_waiting_hart, set_csr, set_icache, set_tlb.
  repeat split; reflexivity.
Qed.

Lemma step_wfi_wait_step h (Hwait : hart_wait h = true) :
  hart_step cfg irqs mtime h HInternal (step_waiting_wfi irqs mtime h).
Proof. apply Step_WfiWait; assumption. Qed.

Lemma step_wfi_fault_user h txns len raw tlb1 ic1
    (Hwait : hart_wait h = false)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None)
    (Hfetch : fetch_instr cfg h txns (FetchOk len raw (Some I_WFI) tlb1 ic1))
    (Hpriv : hart_priv h = PrivU) :
  hart_step cfg irqs mtime h (HBus txns)
    (apply_trap (set_icache (set_tlb h tlb1) ic1) false
      (exception_code ExcIllegalInstr) (zext64 raw)).
Proof. eapply Step_WFIFault; eassumption. Qed.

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

(* WFI has no compressed encoding, so every successful fetch decodes it
   through the 32-bit path and reports length four. *)
Local Definition excludes_wfi16 (bits : Z) : bool :=
  match decode16 (Z_to_bv 16 bits) with
  | Some I_WFI => false
  | _ => true
  end.

Local Lemma all_halfwords_exclude_wfi :
  List.forallb excludes_wfi16 (seqZ 0 65536) = true.
Proof. vm_compute. reflexivity. Qed.


Lemma decode16_not_wfi (raw : word16) : decode16 raw <> Some I_WFI.
Proof.
  intro Hdecoded.
  assert (Hin : List.In (bv_unsigned raw) (seqZ 0 65536)).
  { rewrite <- list_elem_of_In, elem_of_seqZ.
    exact (bv_unsigned_in_range 16 raw). }
  pose proof (proj1 (List.forallb_forall _ _) all_halfwords_exclude_wfi
    (bv_unsigned raw) Hin) as Hcheck.
  unfold excludes_wfi16 in Hcheck.
  rewrite Z_to_bv_bv_unsigned, Hdecoded in Hcheck. discriminate Hcheck.
Qed.

Theorem fetch_wfi_length_four cfg h txns len raw tlb1 ic1 :
  fetch_instr cfg h txns (FetchOk len raw (Some I_WFI) tlb1 ic1) -> len = 4.
Proof.
  intro Hfetch. inversion Hfetch; subst; try reflexivity.
  exfalso. eapply decode16_not_wfi. eassumption.
Qed.
