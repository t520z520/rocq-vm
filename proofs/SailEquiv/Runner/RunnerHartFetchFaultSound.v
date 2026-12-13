(** * Relating runner fetch faults to the machine's trap step *)
From Stdlib Require Import List.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT Interface.
From RocqVM.ISA Require Import CSR Hart FloatFlocq.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import RunnerSystemSchedule RunnerHartInterruptSound
  RunnerSv39WalkSound RunnerTranslationSound RunnerFetchSound.

Import ListNotations.

Theorem exec_hart_step_fetch_fault_sound bcfg hid exec sys h exc va tlb after_fetch :
  let cfg := board_to_platform_cfg bcfg hid in
  let master := MasterHart hid in
  runner_ptw_reads_match bcfg master ->
  runner_fetch_reads_match bcfg master ->
  runner_state_agrees exec sys ->
  sys_harts sys !! hid = Some h ->
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs bcfg sys hid)
    (clint_mtime (sys_clint sys)) = None ->
  exec_fetch_instr bcfg cfg master h exec = (FetchFault exc va tlb, after_fetch) ->
  exists next, sys_step bcfg sys EvSilent next /\
    runner_state_agrees (exec_hart_step bcfg hid exec) next.
Proof.
  intros cfg master Hptw Hfetch Hrel Hhart Hbuf Hwait Hirq Hrun.
  destruct (exec_fetch_instr_sound bcfg cfg master h exec sys (FetchFault exc va tlb)
    after_fetch Hptw Hfetch Hrel Hrun) as (txns & after_sys & out & Hsource & Hmatched & Hbus & Hafter).
  inversion Hmatched; subst out; clear Hmatched.
  unfold exec_hart_step, exec_hart_step_with_wfi_exit.
  assert (Hfind : esys_harts exec !! hid = Some h)
    by now rewrite (runner_harts_agree _ _ Hrel).
  assert (Htime : clint_mtime (esys_clint exec) = clint_mtime (sys_clint sys))
    by now rewrite (runner_clint_agrees _ _ Hrel).
  fold cfg master.
  rewrite Hfind, Hbuf, Hwait, (runner_interrupt_inputs_agree _ _ _ _ Hrel), Htime, Hirq, Hrun.
  eexists. split.
  - eapply Sys_HartBus; [exact Hhart| |exact Hbus].
    unfold board_hart_step, runner_translation_policy in *.
    fold cfg. destruct (vb_sail_profile bcfg);
      exact (StepUsing_FetchFault _ HartEvent (fun _ ev => ev) cfg _ _ h
        txns exc va tlb Hwait Hirq Hsource).
  - destruct Hafter as [Hharts ? ? ? ? ? ? ?].
    constructor; simpl; try assumption. now rewrite Hharts.
Qed.
