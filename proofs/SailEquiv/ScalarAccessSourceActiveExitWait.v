(** * Changing the WFI-exit bit at an active handwritten hart boundary *)
From Stdlib Require Import ZArith.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.

Local Lemma select_pending_interrupt_with_wfi_exit cs priv irqs mtime exit_wait :
  select_pending_interrupt cs priv (with_wfi_exit irqs exit_wait) mtime =
  select_pending_interrupt cs priv irqs mtime.
Proof. destruct irqs. reflexivity. Qed.

Local Lemma csr_read_with_wfi_exit cfg cs priv irqs mtime csr exit_wait :
  csr_read cfg cs priv (with_wfi_exit irqs exit_wait) mtime csr =
  csr_read cfg cs priv irqs mtime csr.
Proof. destruct irqs. reflexivity. Qed.

Local Ltac solve_active_step_premise :=
  first [eassumption |
    rewrite ?select_pending_interrupt_with_wfi_exit, ?csr_read_with_wfi_exit;
    eassumption].

Theorem hart_step_using_active_wfi_exit `{FloatOps} translate E emit cfg irqs mtime h event final
    exit_a exit_b :
  hart_wait h = false ->
  hart_step_using translate E emit cfg (with_wfi_exit irqs exit_a) mtime h event final ->
  hart_step_using translate E emit cfg (with_wfi_exit irqs exit_b) mtime h event final.
Proof.
  intros Hactive Hstep. destruct Hstep; try congruence.
  all: rewrite ?select_pending_interrupt_with_wfi_exit, ?csr_read_with_wfi_exit in *.
  - eapply StepUsing_SbufDrain; solve_active_step_premise.
  - eapply StepUsing_TlbEvict; solve_active_step_premise.
  - eapply StepUsing_ICacheEvict; solve_active_step_premise.
  - eapply StepUsing_Interrupt; solve_active_step_premise.
  - eapply StepUsing_FetchFault; solve_active_step_premise.
  - eapply StepUsing_IllegalInstr; solve_active_step_premise.
  - eapply StepUsing_UpperImm; solve_active_step_premise.
  - eapply StepUsing_Jump; solve_active_step_premise.
  - eapply StepUsing_Branch; solve_active_step_premise.
  - eapply StepUsing_IntALU; solve_active_step_premise.
  - eapply StepUsing_Load; solve_active_step_premise.
  - eapply StepUsing_LoadFault; solve_active_step_premise.
  - eapply StepUsing_Store; solve_active_step_premise.
  - eapply StepUsing_StoreFault; solve_active_step_premise.
  - eapply StepUsing_LR; solve_active_step_premise.
  - eapply StepUsing_SC_Success; solve_active_step_premise.
  - eapply StepUsing_SC_Fail; solve_active_step_premise.
  - eapply StepUsing_AMO; solve_active_step_premise.
  - eapply StepUsing_AtomicMisaligned; solve_active_step_premise.
  - eapply StepUsing_AtomicTransOrProtFault; solve_active_step_premise.
  - eapply StepUsing_AtomicBusFault; solve_active_step_premise.
  - eapply StepUsing_FP_Disabled; solve_active_step_premise.
  - eapply StepUsing_FP_Load; solve_active_step_premise.
  - eapply StepUsing_FP_LoadFault; solve_active_step_premise.
  - eapply StepUsing_FP_Store; solve_active_step_premise.
  - eapply StepUsing_FP_StoreFault; solve_active_step_premise.
  - eapply StepUsing_FP_WriteFreg; solve_active_step_premise.
  - eapply StepUsing_FP_WriteXreg; solve_active_step_premise.
  - eapply StepUsing_FP_IllegalRM; solve_active_step_premise.
  - eapply StepUsing_CSR; solve_active_step_premise.
  - eapply StepUsing_CSRFault; solve_active_step_premise.
  - eapply StepUsing_ECall; solve_active_step_premise.
  - eapply StepUsing_EBreak; solve_active_step_premise.
  - eapply StepUsing_MRET; solve_active_step_premise.
  - eapply StepUsing_SRET; solve_active_step_premise.
  - eapply StepUsing_XRetFault; solve_active_step_premise.
  - eapply StepUsing_WFI; solve_active_step_premise.
  - eapply StepUsing_WFIFault; solve_active_step_premise.
  - eapply StepUsing_Fence; solve_active_step_premise.
  - eapply StepUsing_FenceI; solve_active_step_premise.
  - eapply StepUsing_SFenceVMA; solve_active_step_premise.
  - eapply StepUsing_SFenceVMAFault; solve_active_step_premise.
Qed.

Theorem hart_labeled_macro_active_wfi_exit `{FloatOps} {B}
    translate cfg irqs mtime (bus : BusSlaveRel B) h b observation final final_bus
    exit_a exit_b :
  hart_wait h = false ->
  hart_labeled_macro_step translate cfg (with_wfi_exit irqs exit_a) mtime bus
    h b observation final final_bus ->
  hart_labeled_macro_step translate cfg (with_wfi_exit irqs exit_b) mtime bus
    h b observation final final_bus.
Proof.
  intros Hactive Hmacro.
  destruct Hmacro as [h b outcome event h1 b1 b2 Hempty Haction Hbus Hdrain].
  econstructor; [exact Hempty| |exact Hbus|exact Hdrain].
  destruct Haction as [h outcome txns h' Hstep | h irq Hwait Hirq | h Hwait].
  - apply LabeledBoundaryBus.
    eapply hart_step_using_active_wfi_exit; eassumption.
  - apply LabeledBoundaryInterrupt; [exact Hwait|].
    now rewrite select_pending_interrupt_with_wfi_exit in Hirq |- *.
  - congruence.
Qed.
