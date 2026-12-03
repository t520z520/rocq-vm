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
(* WFI wake: the forced-exit TW result and the real wake branch.       *)
(*                                                                    *)
(* The generated [run_hart_waiting] checks mstatus.TW on the forced    *)
(* WFI exit path.  It does not globally ignore TW.  The handwritten    *)
(* model may trap immediately at WFI entry, while this faithful Sail   *)
(* export traps on forced exit; the ISA permits such a bounded wait.   *)
(* This file proves the actual generated outcomes and records the      *)
(* phase-aware PC/counter relation needed to schedule the two models.  *)
(* It does not edit vendored Sail or any shared source file.           *)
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
(* Phase-aware relation sketch.                                       *)
(*                                                                    *)
(* While the VM is waiting, the handwritten PC has already advanced   *)
(* to [pc + 4], while the Sail PC is still on WFI and nextPC holds     *)
(* [pc + 4].  The VM counters are one retirement ahead of the Sail     *)
(* counters.  A wake run writes HART_ACTIVE but does not commit PC or  *)
(* retire the instruction; a following [tick_pc] commits to the VM PC. *)
(* ------------------------------------------------------------------ *)

Definition wfi_wait_pc_phase (h : HartState) (s : ST.regstate) : Prop :=
  hart_wait h = true /\
  hart_pc h = PCBridge.sail_nextpc s /\
  PCBridge.sail_nextpc s = bv_add_Z (PCBridge.sail_pc s) 4.

Definition wfi_retired_phase (cs : CsrState) (s : ST.regstate)
    (inc_cy inc_ir : bool) : Prop :=
  csr_mcycle cs =
    (if inc_cy then bv_add_Z (ST.register_lookup ClockBridge.sail_mcycle_reg s) 1
     else ST.register_lookup ClockBridge.sail_mcycle_reg s) /\
  csr_minstret cs =
    (if inc_ir then bv_add_Z (ST.register_lookup ClockBridge.sail_minstret_reg s) 1
     else ST.register_lookup ClockBridge.sail_minstret_reg s).

Definition wfi_waiting_phase (h : HartState) (s : ST.regstate)
    (info : ST.instr_info) : Prop :=
  wfi_wait_pc_phase h s /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s =
    ST.HART_WAITING (ST.WAIT_WFI, info).

Definition wfi_woken_phase (h : HartState) (s : ST.regstate)
    (inc_cy inc_ir : bool) : Prop :=
  wfi_wait_pc_phase h s /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  wfi_retired_phase (hart_csr h) s inc_cy inc_ir.

Lemma sail_wake_active_state_hart s :
  ST.register_lookup SailPostlude.sail_hart_state_reg (sail_wake_active_state s) =
  ST.HART_ACTIVE tt.
Proof. unfold sail_wake_active_state. apply register_lookup_set_same. Qed.

Lemma sail_wake_active_state_pc s :
  PCBridge.sail_pc (sail_wake_active_state s) = PCBridge.sail_pc s.
Proof.
  unfold sail_wake_active_state, PCBridge.sail_pc, PCBridge.sail_pc_reg,
    SailPostlude.sail_hart_state_reg.
  apply (register_lookup_set_other (ST.R_HartState ST.hart_state)
    (ST.R_bitvector_64 ST.PC)). reflexivity.
Qed.

Lemma sail_wake_active_state_nextpc s :
  PCBridge.sail_nextpc (sail_wake_active_state s) = PCBridge.sail_nextpc s.
Proof.
  unfold sail_wake_active_state, PCBridge.sail_nextpc, PCBridge.sail_nextpc_reg,
    SailPostlude.sail_hart_state_reg.
  apply (register_lookup_set_other (ST.R_HartState ST.hart_state)
    (ST.R_bitvector_64 ST.nextPC)). reflexivity.
Qed.

Lemma sail_wake_active_state_mcycle s :
  ST.register_lookup ClockBridge.sail_mcycle_reg (sail_wake_active_state s) =
  ST.register_lookup ClockBridge.sail_mcycle_reg s.
Proof.
  unfold sail_wake_active_state, ClockBridge.sail_mcycle_reg,
    SailPostlude.sail_hart_state_reg.
  apply (register_lookup_set_other (ST.R_HartState ST.hart_state)
    (ST.R_bitvector_64 ST.mcycle)). reflexivity.
Qed.

Lemma sail_wake_active_state_minstret s :
  ST.register_lookup ClockBridge.sail_minstret_reg (sail_wake_active_state s) =
  ST.register_lookup ClockBridge.sail_minstret_reg s.
Proof.
  unfold sail_wake_active_state, ClockBridge.sail_minstret_reg,
    SailPostlude.sail_hart_state_reg.
  apply (register_lookup_set_other (ST.R_HartState ST.hart_state)
    (ST.R_bitvector_64 ST.minstret)). reflexivity.
Qed.

Lemma wfi_wait_pc_phase_after_wake h s
    (H : wfi_wait_pc_phase h s) :
  wfi_wait_pc_phase h (sail_wake_active_state s).
Proof.
  unfold wfi_wait_pc_phase in *.
  destruct H as [Hw [Hpc Hnext]].
  split; [exact Hw | split].
  - rewrite sail_wake_active_state_nextpc. exact Hpc.
  - rewrite sail_wake_active_state_nextpc, sail_wake_active_state_pc. exact Hnext.
Qed.

Lemma wfi_retired_phase_after_wake cs s inc_cy inc_ir
    (H : wfi_retired_phase cs s inc_cy inc_ir) :
  wfi_retired_phase cs (sail_wake_active_state s) inc_cy inc_ir.
Proof.
  unfold wfi_retired_phase in *.
  destruct H as [Hcy Hir].
  split.
  - rewrite sail_wake_active_state_mcycle. exact Hcy.
  - rewrite sail_wake_active_state_minstret. exact Hir.
Qed.

Lemma wfi_woken_phase_from_waiting h s info inc_cy inc_ir
    (Hwait : wfi_waiting_phase h s info)
    (Hcount : wfi_retired_phase (hart_csr h) s inc_cy inc_ir) :
  wfi_woken_phase h (sail_wake_active_state s) inc_cy inc_ir.
Proof.
  unfold wfi_waiting_phase in Hwait.
  destruct Hwait as [Hpc _].
  unfold wfi_woken_phase.
  split; [now apply wfi_wait_pc_phase_after_wake | split].
  - apply sail_wake_active_state_hart.
  - now apply wfi_retired_phase_after_wake.
Qed.

Lemma sail_tick_pc_commits_to_vm_pc fallback h s
    (Hphase : wfi_wait_pc_phase h s) :
  exists s' tr, sail_run (with_registers fallback) (Sail.tick_pc tt) s tt s' tr /\
    PCBridge.sail_pc s' = hart_pc h.
Proof.
  destruct (PCBridge.sail_tick_pc_runs fallback s) as [tr Hrun].
  exists (PCBridge.put_sail_pc s (PCBridge.sail_nextpc s)), tr.
  split; [exact Hrun |].
  unfold wfi_wait_pc_phase in Hphase.
  destruct Hphase as [_ [Hpc _]].
  rewrite PCBridge.sail_pc_put_pc. symmetry. exact Hpc.
Qed.

(* A concrete schedule fragment: real wake run, then a real PC commit.
   This is the point at which the post-wake Sail PC matches the VM PC. *)
Theorem sail_machine_wake_then_tick_commits_vm_pc
    fallback h s step_no info exit_wait
    (Hwake : exists tr, sail_run (with_registers fallback)
      (Sail.shouldWakeForInterrupt tt) s true s tr)
    (Hphase : wfi_wait_pc_phase h s) :
  exists s2 tr1 tr2,
    sail_run (with_registers fallback)
      (Sail.run_hart_waiting step_no ST.WAIT_WFI info exit_wait) s
      (ST.Step_Execute (ST.Retire_Success tt, info))
      (sail_wake_active_state s) tr1 /\
    sail_run (with_registers fallback) (Sail.tick_pc tt)
      (sail_wake_active_state s) tt s2 tr2 /\
    PCBridge.sail_pc s2 = hart_pc h.
Proof.
  destruct (sail_run_hart_waiting_wake_success fallback s step_no
    ST.WAIT_WFI info exit_wait Hwake) as [t1 Hrun].
  destruct (sail_tick_pc_commits_to_vm_pc fallback h (sail_wake_active_state s)
    (wfi_wait_pc_phase_after_wake h s Hphase)) as [s2 [t2 [Htick Hpc]]].
  exists s2, t1, t2. split; [exact Hrun | split; assumption].
Qed.
