From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast FloatOps CSR Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro XRegBridge PCBridge ClockBridge
  SailPostlude TryStepSuccess SailIrqUpdate WfiEquiv.

Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* WFI wake: generated Sail wake and forced-exit outcomes, alongside  *)
(* direct consequences of the current handwritten waiting transition.  *)
(* ------------------------------------------------------------------ *)

Module SI := ST.Interface.

Definition sail_mstatus_reg_wake : ST.register := ST.R_bitvector_64 ST.mstatus.
Definition sail_mie_reg_wake : ST.register := ST.R_bitvector_64 ST.mie.

Definition sail_wake_active_state (s : ST.regstate) : ST.regstate :=
  ST.register_set SailPostlude.sail_hart_state_reg (ST.HART_ACTIVE tt) s.

(* ------------------------------------------------------------------ *)
(* Real [shouldWakeForInterrupt].                                      *)
(* ------------------------------------------------------------------ *)

(* The caller supplies actual runs of [read_mip] and the mie register
   value; the conclusion is a run of the generated monad, not an abstract
   wake predicate. *)
Lemma sail_shouldWakeForInterrupt_exact fallback s mip mie (b : bool)
    (Hmip : exists tr, sail_run (with_registers fallback)
      (Sail.read_mip ST.IncludePlatformInterrupts) s mip s tr)
    (Hmie : ST.register_lookup sail_mie_reg_wake s = mie)
    (Hval : neq_vec (and_vec mip mie) SailIrqUpdate.sail_zero64 = b) :
  exists tr, sail_run (with_registers fallback) (Sail.shouldWakeForInterrupt tt)
    s b s tr.
Proof.
  unfold Sail.shouldWakeForInterrupt.
  destruct Hmip as [tm Hmip_run].
  destruct (SailIrqUpdate.read_reg_runs fallback s sail_mie_reg_wake) as [ti Hi].
  rewrite Hmie in Hi.
  eapply bind_exists with (v := mip) (s1 := s); [exists tm; exact Hmip_run |].
  cbn beta.
  eapply bind_exists with (v := mie) (s1 := s); [exists ti; exact Hi |].
  cbn beta. rewrite SailIrqUpdate.zeros64_eq, Hval.
  apply SailIrqUpdate.return_runs.
Qed.

(* ------------------------------------------------------------------ *)
(* Successful wake through the generated [shouldWakeForInterrupt].     *)
(* ------------------------------------------------------------------ *)

Theorem sail_run_hart_waiting_wake_success fallback s step_no wr info exit_wait
    (Hwake : exists tr, sail_run (with_registers fallback)
      (Sail.shouldWakeForInterrupt tt) s true s tr) :
  exists tr, sail_run (with_registers fallback)
    (Sail.run_hart_waiting step_no wr info exit_wait) s
    (ST.Step_Execute (ST.Retire_Success tt, info))
    (sail_wake_active_state s) tr.
Proof.
  destruct Hwake as [tw Hwake].
  eexists. eapply sail_run_bind; [exact Hwake |].
  cbn beta iota.
  cbn [Sail.get_config_print_instr].
  unfold sail_wake_active_state.
  eapply run_sail_sound with (fuel := 4%nat).
  cbn [run_sail with_registers ST.Defs.bind ST.Defs.bind0 ST.Interface.iMon_bind
       ST.Defs.returnm ST.returnM ST.Defs.read_reg ST.Defs.write_reg
       Sail.get_config_print_instr].
  reflexivity.
Qed.

(* End-to-end machine wake from actual mip/mie inputs.  The [and_vec]
   condition is exactly the generated wake decision. *)
Theorem sail_run_hart_waiting_wake_machine_from_mip_mie
    fallback s step_no info exit_wait mip mie
    (Hmip : exists tr, sail_run (with_registers fallback)
      (Sail.read_mip ST.IncludePlatformInterrupts) s mip s tr)
    (Hmie : ST.register_lookup sail_mie_reg_wake s = mie)
    (Hneq : neq_vec (and_vec mip mie) SailIrqUpdate.sail_zero64 = true) :
  exists tr, sail_run (with_registers fallback)
    (Sail.run_hart_waiting step_no ST.WAIT_WFI info exit_wait) s
    (ST.Step_Execute (ST.Retire_Success tt, info))
    (sail_wake_active_state s) tr.
Proof.
  apply sail_run_hart_waiting_wake_success with (wr := ST.WAIT_WFI).
  exact (sail_shouldWakeForInterrupt_exact fallback s mip mie true Hmip Hmie Hneq).
Qed.

(* ------------------------------------------------------------------ *)
(* Forced WFI exit in Supervisor mode.                                 *)
(* ------------------------------------------------------------------ *)

(* This is the generated lines 107216--107252 branch: after the wake
   test is false and [exit_wait] is true, Supervisor mode reads mstatus
   and returns Illegal_Instruction when TW=1. *)
Theorem sail_run_hart_waiting_forced_supervisor_tw
    fallback s step_no info (MS : mword 64)
    (Hnowake : exists tr, sail_run (with_registers fallback)
      (Sail.shouldWakeForInterrupt tt) s false s tr)
    (Hpriv : ST.register_lookup WfiEquiv.sail_priv_reg_wfi s = ST.Supervisor)
    (Hms : ST.register_lookup sail_mstatus_reg_wake s = MS)
    (HTW : @eq_vec 1 (Sail._get_Mstatus_TW MS) ('b"1") = true) :
  exists tr, sail_run (with_registers fallback)
    (Sail.run_hart_waiting step_no ST.WAIT_WFI info true) s
    (ST.Step_Execute (ST.Illegal_Instruction tt, info))
    (sail_wake_active_state s) tr.
Proof.
  destruct Hnowake as [tn Hnowake].
  eexists. eapply sail_run_bind; [exact Hnowake |].
  cbn beta iota.
  cbn [Sail.get_config_print_instr].
  unfold sail_wake_active_state, WfiEquiv.sail_priv_reg_wfi,
    sail_mstatus_reg_wake in *.
  eapply run_sail_sound with (fuel := 8%nat).
  cbn [run_sail with_registers ST.Defs.bind ST.Defs.bind0 ST.Interface.iMon_bind
       ST.Defs.returnm ST.returnM ST.Defs.read_reg ST.Defs.write_reg
       Sail.get_config_print_instr].
  rewrite (register_lookup_set_other (ST.R_HartState ST.hart_state)
    (ST.R_Privilege ST.cur_privilege) (ST.HART_ACTIVE tt) s) by reflexivity.
  rewrite Hpriv.
  cbn [with_registers ST.Defs.bind ST.Defs.bind0 ST.Interface.iMon_bind
       ST.Defs.returnm ST.returnM].
  rewrite (register_lookup_set_other (ST.R_HartState ST.hart_state)
    (ST.R_bitvector_64 ST.mstatus) (ST.HART_ACTIVE tt) s) by reflexivity.
  rewrite Hms, HTW.
  reflexivity.
Qed.

Theorem sail_run_hart_waiting_forced_supervisor_no_tw
    fallback s step_no info (MS : mword 64)
    (Hnowake : exists tr, sail_run (with_registers fallback)
      (Sail.shouldWakeForInterrupt tt) s false s tr)
    (Hpriv : ST.register_lookup WfiEquiv.sail_priv_reg_wfi s = ST.Supervisor)
    (Hms : ST.register_lookup sail_mstatus_reg_wake s = MS)
    (HTW : @eq_vec 1 (Sail._get_Mstatus_TW MS) ('b"1") = false) :
  exists tr, sail_run (with_registers fallback)
    (Sail.run_hart_waiting step_no ST.WAIT_WFI info true) s
    (ST.Step_Execute (ST.Retire_Success tt, info))
    (sail_wake_active_state s) tr.
Proof.
  destruct Hnowake as [tn Hnowake].
  eexists. eapply sail_run_bind; [exact Hnowake |].
  cbn beta iota.
  cbn [Sail.get_config_print_instr].
  unfold sail_wake_active_state, WfiEquiv.sail_priv_reg_wfi,
    sail_mstatus_reg_wake in *.
  eapply run_sail_sound with (fuel := 8%nat).
  cbn [run_sail with_registers ST.Defs.bind ST.Defs.bind0 ST.Interface.iMon_bind
       ST.Defs.returnm ST.returnM ST.Defs.read_reg ST.Defs.write_reg
       Sail.get_config_print_instr].
  rewrite (register_lookup_set_other (ST.R_HartState ST.hart_state)
    (ST.R_Privilege ST.cur_privilege) (ST.HART_ACTIVE tt) s) by reflexivity.
  rewrite Hpriv.
  cbn [with_registers ST.Defs.bind ST.Defs.bind0 ST.Interface.iMon_bind
       ST.Defs.returnm ST.returnM].
  rewrite (register_lookup_set_other (ST.R_HartState ST.hart_state)
    (ST.R_bitvector_64 ST.mstatus) (ST.HART_ACTIVE tt) s) by reflexivity.
  rewrite Hms, HTW.
  reflexivity.
Qed.

(* The forced Supervisor TW=1 result connected to the actual generated
   shouldWakeForInterrupt decision, not just an assumed false branch. *)
Theorem sail_run_hart_waiting_forced_supervisor_tw_from_mip_mie
    fallback s step_no info MS mip mie
    (Hmip : exists tr, sail_run (with_registers fallback)
      (Sail.read_mip ST.IncludePlatformInterrupts) s mip s tr)
    (Hmie : ST.register_lookup sail_mie_reg_wake s = mie)
    (Hneq : neq_vec (and_vec mip mie) SailIrqUpdate.sail_zero64 = false)
    (Hpriv : ST.register_lookup WfiEquiv.sail_priv_reg_wfi s = ST.Supervisor)
    (Hms : ST.register_lookup sail_mstatus_reg_wake s = MS)
    (HTW : @eq_vec 1 (Sail._get_Mstatus_TW MS) ('b"1") = true) :
  exists tr, sail_run (with_registers fallback)
    (Sail.run_hart_waiting step_no ST.WAIT_WFI info true) s
    (ST.Step_Execute (ST.Illegal_Instruction tt, info))
    (sail_wake_active_state s) tr.
Proof.
  apply sail_run_hart_waiting_forced_supervisor_tw with (MS := MS); try assumption.
  exact (sail_shouldWakeForInterrupt_exact fallback s mip mie false Hmip Hmie Hneq).
Qed.

(* ------------------------------------------------------------------ *)
(* Handwritten waiting outcomes.  A timed stay increments mcycle only;
   exit retires WFI at the original PC + 4, while a TW fault traps.       *)

Section VmWait.
Context `{FloatOps}.

Lemma step_waiting_wfi_timed_stay irqs mtime h
    (Hidle : pending_interrupts (hart_csr h) irqs mtime = Z_to_bv 64 0)
    (Hnoexit : irq_exit_wfi irqs = false) :
  step_waiting_wfi irqs mtime h = tick_waiting_hart h.
Proof. unfold step_waiting_wfi. rewrite Hidle, Hnoexit. reflexivity. Qed.

Lemma step_waiting_wfi_pending_exit irqs mtime h
    (Hpending : pending_interrupts (hart_csr h) irqs mtime <> Z_to_bv 64 0) :
  step_waiting_wfi irqs mtime h = retire_waiting_wfi h.
Proof.
  unfold step_waiting_wfi.
  destruct (bool_decide (pending_interrupts (hart_csr h) irqs mtime <> Z_to_bv 64 0)) eqn:E.
  - reflexivity.
  - apply bool_decide_eq_false in E. contradiction.
Qed.

Lemma step_waiting_wfi_forced_exit irqs mtime h
    (Hidle : pending_interrupts (hart_csr h) irqs mtime = Z_to_bv 64 0)
    (Hex : irq_exit_wfi irqs = true)
    (Htw : wfi_tw_fault h = false) :
  step_waiting_wfi irqs mtime h = retire_waiting_wfi h.
Proof. unfold step_waiting_wfi. rewrite Hidle, Hex, Htw. reflexivity. Qed.

Lemma step_waiting_wfi_forced_tw_trap irqs mtime h
    (Hidle : pending_interrupts (hart_csr h) irqs mtime = Z_to_bv 64 0)
    (Hex : irq_exit_wfi irqs = true)
    (Htw : wfi_tw_fault h = true) :
  step_waiting_wfi irqs mtime h =
    apply_trap h false (exception_code ExcIllegalInstr) (Z_to_bv 64 0x10500073).
Proof. unfold step_waiting_wfi. rewrite Hidle, Hex, Htw. reflexivity. Qed.

End VmWait.
