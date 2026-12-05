(* Active-step MTI short circuit and VM interrupt-boundary connector.

   The Sail [run_hart_active] control flow checks pending triggers first,
   then [dispatchInterrupt], and only after that proceeds toward fetch.  This
   file proves that under the profile-generated MTI dispatch run and the
   configured Sdtrig-disabled (no pending trigger) check, the active step
   returns [Step_Pending_Interrupt (I_M_Timer, Machine)] with an unchanged
   state: the fetch and instruction execution suffix is not entered.

   It also supplies the VM connector for the same selected interrupt:
   [BoundaryInterrupt] and an empty-buffer [hart_seq_macro_step] whose only
   action is [apply_trap] for [IrqMTimer].

   Trap CSR writes are deliberately left to the separate TrapEquivRegisters
   obligation; this file only establishes control-flow short-circuit and the
   boundary macro connector. *)

From Stdlib Require Import List ZArith Lia Bool NArith.
From stdpp Require Import decidable bitvector.definitions bitvector.tactics.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn SailMacro
  SeqMacro StoreBuffer RamReadAdapter RamWriteAdapter SailPostlude SailIrqUpdate
  IrqEquivSelect IrqEquivTimer IrqEquivTimerDispatch IrqEquivTimerProfile ClockBridge.
Open Scope Z_scope.

Ltac active_step H :=
  eapply run_lift_then_catch; [intros; reflexivity | exact H | cbn beta iota zeta].
Ltac active_reg :=
  eapply run_lift_then_catch; [intros; reflexivity |
    econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Lemma timer_frame_priv s :
  ST.register_lookup sail_priv_reg (ST.register_set r_mip sail_timer_word s) =
  ST.register_lookup sail_priv_reg s.
Proof. apply register_lookup_set_other. reflexivity. Qed.

Lemma pending_trigger_disabled p :
  Sail.find_highest_priority_pending_trigger p = ST.returnM None.
Proof.
  unfold Sail.find_highest_priority_pending_trigger.
  rewrite SailPostlude.sail_sdtrig_disabled. reflexivity.
Qed.

Lemma run_hart_active_pending_interrupt base size s ram step_no intr priv
    (Hdisp : exists tr, sail_run (registers_and_ram_reads base size)
      (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
      (s, ram) (Some (intr, priv)) (s, ram) tr) :
  exists tr, sail_run (registers_and_ram_reads base size)
    (Sail.run_hart_active step_no) (s, ram)
    (ST.Step_Pending_Interrupt (intr, priv)) (s, ram) tr.
Proof.
  destruct Hdisp as [tdisp Hdisp].
  unfold Sail.run_hart_active.
  eexists.
  active_reg.
  rewrite pending_trigger_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  active_reg.
  active_step Hdisp.
  cbn [ST.Defs.bind0 ST.Defs.early_return ST.Defs.throw ST.Defs.catch_early_return
       ST.Defs.try_catch ST.Defs.bind ST.Interface.iMon_bind].
  econstructor.
Qed.

Lemma hart_sbuf_apply_trap h is_irq code tval :
  hart_sbuf (apply_trap h is_irq code tval) = hart_sbuf h.
Proof. unfold apply_trap. destruct (take_trap (hart_csr h) (hart_priv h) (hart_pc h) is_irq code tval) as [[priv' pc'] cs']. reflexivity. Qed.

Lemma set_sbuf_nil_of_empty h :
  hart_sbuf h = [] -> set_sbuf h [] = h.
Proof. intro H. destruct h. cbn in *. subst. reflexivity. Qed.

Lemma boundary_interrupt_mti `{FloatOps} cfg irqs mtime h
    (Hwait : hart_wait h = false)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime =
      Some IrqMTimer) :
  hart_boundary_action cfg irqs mtime h HInternal
    (apply_trap h true (interrupt_code IrqMTimer) (Z_to_bv 64 0)).
Proof. econstructor; assumption. Qed.

Lemma hart_seq_macro_step_mti_set_sbuf `{FloatOps} (B : Type) (bus : BusSlaveRel B)
    cfg irqs mtime h (b : B)
    (Hsbuf : hart_sbuf h = [])
    (Hwait : hart_wait h = false)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime =
      Some IrqMTimer) :
  let h1 := apply_trap h true (interrupt_code IrqMTimer) (Z_to_bv 64 0) in
  hart_seq_macro_step cfg irqs mtime bus h b
    (map drain_txn (hart_sbuf h1)) (set_sbuf h1 []) b.
Proof.
  intros h1.
  assert (Hsbuf1 : hart_sbuf h1 = []) by (unfold h1; rewrite hart_sbuf_apply_trap; exact Hsbuf).
  eapply SeqMacro with (ev := HInternal) (h1 := h1) (b1 := b) (b2 := b).
  - exact Hsbuf.
  - apply boundary_interrupt_mti; assumption.
  - constructor.
  - cbn [hart_event_txns]. rewrite Hsbuf1. constructor.
Qed.

Lemma hart_seq_macro_step_mti_empty `{FloatOps} (B : Type) (bus : BusSlaveRel B)
    cfg irqs mtime h (b : B)
    (Hsbuf : hart_sbuf h = [])
    (Hwait : hart_wait h = false)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime =
      Some IrqMTimer) :
  hart_seq_macro_step cfg irqs mtime bus h b []
    (apply_trap h true (interrupt_code IrqMTimer) (Z_to_bv 64 0)) b.
Proof.
  assert (Hsb : hart_sbuf (apply_trap h true (interrupt_code IrqMTimer) (Z_to_bv 64 0)) = []).
  { rewrite hart_sbuf_apply_trap. exact Hsbuf. }
  assert (Hs : set_sbuf (apply_trap h true (interrupt_code IrqMTimer) (Z_to_bv 64 0)) []
    = apply_trap h true (interrupt_code IrqMTimer) (Z_to_bv 64 0)).
  { apply set_sbuf_nil_of_empty. exact Hsb. }
  assert (Hs7 : set_sbuf (apply_trap h true 7 (Z_to_bv 64 0)) []
    = apply_trap h true 7 (Z_to_bv 64 0)).
  { apply set_sbuf_nil_of_empty.
    rewrite hart_sbuf_apply_trap. exact Hsbuf. }
  pose proof (hart_seq_macro_step_mti_set_sbuf B bus cfg irqs mtime h b Hsbuf Hwait Hsel) as Hseq.
  cbn zeta in Hseq.
  rewrite Hsb in Hseq. cbn in Hseq.
  rewrite Hs7 in Hseq.
  exact Hseq.
Qed.

Theorem update_mip_timer_active_mti_short_circuit
    base size ram cs irqs mtime s Misa M MS step_no
    (Hmip : ST.register_lookup r_mip s = sail_zero64)
    (Hmsip_sail : access_vec_dec (ST.register_lookup r_msip s) 0 = ('b"0"))
    (Hsig : ST.register_lookup r_sig_msip s = ('b"0"))
    (Htimer : Sail.zopz0zIzJ_u (ST.register_lookup r_mtimecmp s)
      (ST.register_lookup r_mtime s) = true)
    (Hstce : Sail._get_MEnvcfg_STCE (ST.register_lookup r_menvcfg s) = ('b"0"))
    (Hmisa : ST.register_lookup sail_r_misa s = Misa)
    (HS : @eq_vec 1 (Sail._get_Misa_S Misa) ('b"1") = true)
    (Hmie : ST.register_lookup r_mie s = M)
    (Hmie7 : bv_bit M 7 = true)
    (Hms : ST.register_lookup sail_r_mstatus s = MS)
    (HMIE : @eq_vec 1 (Sail._get_Mstatus_MIE MS) ('b"1") = true)
    (Hmd : ST.register_lookup sail_r_mideleg s = sail_zero64)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (Hsig_meip_zero :
       ST.register_lookup r_sig_meip (ST.register_set r_mip sail_timer_word s) = ('b"0"))
    (Hvm_MIE : bv_bit (csr_mstatus cs) mstatus_MIE_bit = true)
    (Hmtip_rel : irq_mtip irqs =
      Sail.zopz0zIzJ_u (ST.register_lookup r_mtimecmp s)
        (ST.register_lookup r_mtime s))
    (Hvm_mie7 : bv_bit (csr_mie cs) 7 = true)
    (Hvm_meip : irq_meip irqs = false)
    (Hvm_msip : irq_msip irqs = false)
    (Hvm_d11 : bv_bit (csr_mideleg cs) 11 = false)
    (Hvm_d3 : bv_bit (csr_mideleg cs) 3 = false)
    (Hvm_d7 : bv_bit (csr_mideleg cs) 7 = false) :
  (exists (ip : mword 64), exists (ipm : mword 64), exists trU trR trD trA,
     sail_run (with_registers reject_effects) (Sail.update_mip tt) s tt
       (ST.register_set r_mip sail_timer_word s) trU /\
     sail_run (with_registers reject_effects) (Sail.read_mip ST.IncludePlatformInterrupts)
       (ST.register_set r_mip sail_timer_word s) ip
       (ST.register_set r_mip sail_timer_word s) trR /\
     sail_run (with_registers reject_effects) (Sail.dispatchInterrupt ST.Machine)
       (ST.register_set r_mip sail_timer_word s)
       (Some (ST.I_M_Timer, ST.Machine))
       (ST.register_set r_mip sail_timer_word s) trD /\
     sail_run (registers_and_ram_reads base size) (Sail.run_hart_active step_no)
       (ST.register_set r_mip sail_timer_word s, ram)
       (ST.Step_Pending_Interrupt (ST.I_M_Timer, ST.Machine))
       (ST.register_set r_mip sail_timer_word s, ram) trA /\
     bv_bit ip 7 = true /\ bv_bit ipm 7 = true /\
     bv_bit ipm 11 = false /\ bv_bit ipm 3 = false) /\
  bv_bit (pending_interrupts cs irqs mtime) 7 = true /\
  select_pending_interrupt cs PrivM irqs mtime = Some IrqMTimer.
Proof.
  destruct (update_mip_timer_dispatch_profile cs irqs mtime reject_effects s
    Misa M MS Hmip Hmsip_sail Hsig Htimer Hstce Hmisa HS Hmie Hmie7 Hms HMIE Hmd
    Hsig_meip_zero Hvm_MIE Hmtip_rel Hvm_mie7 Hvm_meip Hvm_msip
    Hvm_d11 Hvm_d3 Hvm_d7) as [Hsail Hvm].
  destruct Hsail as [ip [ipm [trU [trR [trD Hrest]]]]].
  destruct Hrest as [Hupd [Hread [Hdisp [Hip7 [Hipm7 [Hipm11 Hipm3]]]]]].
  destruct Hvm as [Hpend Hsel].
  assert (Hpriv' : ST.register_lookup sail_priv_reg
      (ST.register_set r_mip sail_timer_word s) = ST.Machine).
  { rewrite timer_frame_priv. exact Hpriv. }
  pose proof Hdisp as Hdisp_lookup.
  rewrite <- Hpriv' in Hdisp_lookup.
  pose proof (register_run_embeds_into_ram_reads base size ram _
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg
      (ST.register_set r_mip sail_timer_word s)))
    (ST.register_set r_mip sail_timer_word s)
    (Some (ST.I_M_Timer, ST.register_lookup sail_priv_reg
      (ST.register_set r_mip sail_timer_word s)))
    (ST.register_set r_mip sail_timer_word s) trD Hdisp_lookup) as HdispRam.
  destruct (run_hart_active_pending_interrupt base size
    (ST.register_set r_mip sail_timer_word s) ram step_no
    ST.I_M_Timer (ST.register_lookup sail_priv_reg
      (ST.register_set r_mip sail_timer_word s))
    (ex_intro _ trD HdispRam)) as [trA Hactive].
  rewrite Hpriv' in Hactive.
  split.
  - exists ip, ipm, trU, trR, trD, trA.
    repeat split; assumption.
  - split; assumption.
Qed.
