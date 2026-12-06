(** * Soundness of the runner's waiting and pending-interrupt paths *)
From Stdlib Require Import List.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart FloatFlocq.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import RunnerSystemSchedule.

Import ListNotations.

Lemma runner_interrupt_inputs_agree bcfg hid exec sys :
  runner_state_agrees exec sys ->
  with_wfi_exit (exec_derive_irqs bcfg exec hid) false = derive_irqs bcfg sys hid.
Proof.
  intros [_ _ _ Hclint Hplic Huart Hblk Hsig].
  unfold exec_derive_irqs, derive_irqs.
  rewrite Hclint, Hsig.
  unfold exec_effective_plic, effective_plic, exec_device_irq_mask, device_irq_mask.
  rewrite Hplic, Huart, Hblk.
  destruct (vb_sail_profile bcfg); reflexivity.
Qed.

Local Lemma runner_internal_commit_agrees hid h exec sys :
  runner_state_agrees exec sys ->
  runner_state_agrees
    (BuildExecSysState (<[hid := h]> (esys_harts exec)) (esys_rom exec) (esys_ram exec)
      (esys_clint exec) (esys_plic exec) (esys_uart exec) (esys_blk exec)
      (esys_disk exec) (esys_sig exec))
    (BuildSysState (<[hid := h]> (sys_harts sys)) (sys_rom sys) (sys_ram sys)
      (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)).
Proof. intros [Hharts ? ? ? ? ? ? ?]. constructor; simpl; try assumption. now rewrite Hharts. Qed.

Theorem exec_hart_step_absent bcfg hid exec sys :
  runner_state_agrees exec sys ->
  sys_harts sys !! hid = None ->
  exec_hart_step bcfg hid exec = exec.
Proof.
  intros Hrel Hnone. unfold exec_hart_step, exec_hart_step_with_wfi_exit.
  now rewrite (runner_harts_agree _ _ Hrel), Hnone.
Qed.

Theorem exec_hart_step_waiting_sound bcfg hid exec sys h :
  runner_state_agrees exec sys ->
  sys_harts sys !! hid = Some h ->
  hart_sbuf h = [] ->
  hart_wait h = true ->
  exists next, sys_step bcfg sys EvSilent next /\
    runner_state_agrees (exec_hart_step bcfg hid exec) next.
Proof.
  intros Hrel Hhart Hbuf Hwait.
  unfold exec_hart_step, exec_hart_step_with_wfi_exit.
  assert (Hfind : esys_harts exec !! hid = Some h)
    by now rewrite (runner_harts_agree _ _ Hrel).
  rewrite Hfind.
  rewrite Hbuf, Hwait, (runner_interrupt_inputs_agree _ _ _ _ Hrel).
  assert (Htime : clint_mtime (esys_clint exec) = clint_mtime (sys_clint sys))
    by now rewrite (runner_clint_agrees _ _ Hrel).
  rewrite Htime.
  eexists. split.
  - eapply Sys_HartInternal; [exact Hhart|].
    unfold board_hart_step. destruct (vb_sail_profile bcfg);
      apply StepUsing_WfiWait; exact Hwait.
  - apply runner_internal_commit_agrees. exact Hrel.
Qed.

Theorem exec_hart_step_interrupt_sound bcfg hid exec sys h irq :
  runner_state_agrees exec sys ->
  sys_harts sys !! hid = Some h ->
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs bcfg sys hid)
    (clint_mtime (sys_clint sys)) = Some irq ->
  exists next, sys_step bcfg sys EvSilent next /\
    runner_state_agrees (exec_hart_step bcfg hid exec) next.
Proof.
  intros Hrel Hhart Hbuf Hwait Hirq.
  unfold exec_hart_step, exec_hart_step_with_wfi_exit.
  assert (Hfind : esys_harts exec !! hid = Some h)
    by now rewrite (runner_harts_agree _ _ Hrel).
  rewrite Hfind.
  rewrite Hbuf, Hwait, (runner_interrupt_inputs_agree _ _ _ _ Hrel).
  assert (Htime : clint_mtime (esys_clint exec) = clint_mtime (sys_clint sys))
    by now rewrite (runner_clint_agrees _ _ Hrel).
  rewrite Htime. rewrite Hirq.
  eexists. split.
  - eapply Sys_HartInternal; [exact Hhart|].
    unfold board_hart_step. destruct (vb_sail_profile bcfg);
      exact (StepUsing_Interrupt _ HartEvent (fun _ ev => ev) _ _ _ h irq Hwait Hirq).
  - apply runner_internal_commit_agrees. exact Hrel.
Qed.
