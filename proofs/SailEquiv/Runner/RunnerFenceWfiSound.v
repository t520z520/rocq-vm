(** * Runner WFI and fence instructions follow the source board rules *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import base gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatFlocq.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import RunnerSystemSchedule RunnerHartInterruptSound
  RunnerSv39WalkSound RunnerTranslationSound RunnerFetchSound RunnerICacheFrame
  RunnerIntegerStepSound RunnerLoadChunksSound RunnerHartLoadSound RunnerSailCoveredRounds.

Import ListNotations.
Open Scope Z_scope.

Definition runner_fence_wfi_instr (instruction : Instr) : Prop :=
  match instruction with
  | I_Fence _ _ _ | I_FenceI | I_WFI | I_SFenceVMA _ _ => True
  | _ => False
  end.

Local Lemma runner_set_icache_enter_wfi cfg h len ic :
  set_icache (enter_wfi cfg h len) ic = enter_wfi cfg (set_icache h ic) len.
Proof. unfold enter_wfi. destruct (cfg_wfi_is_nop cfg); reflexivity. Qed.

Theorem exec_hart_step_fence_wfi_sound board hid exec sys h len raw instruction tlb ic mid_exec :
  let cfg := board_to_platform_cfg board hid in
  let master := MasterHart hid in
  runner_ptw_reads_match board master ->
  runner_fetch_reads_match board master ->
  runner_state_agrees exec sys ->
  sys_harts sys !! hid = Some h ->
  hart_icache h = ∅ ->
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys hid)
    (clint_mtime (sys_clint sys)) = None ->
  exec_fetch_instr board cfg master h exec =
    (FetchOk len raw (Some instruction) tlb ic, mid_exec) ->
  runner_fence_wfi_instr instruction ->
  exists next, sys_silent_steps board sys next /\
    runner_state_agrees (exec_hart_step board hid exec) next.
Proof.
  intros cfg master Hptw Hloads Hrelated Hhart Hcache Hbuf Hwait Hnone Hexec Hcovered.
  pose proof (exec_fetch_instr_preserves_icache _ _ _ _ _ _ _ _ _ _ _ Hexec) as Hic.
  rewrite Hcache in Hic. subst ic.
  destruct (exec_fetch_instr_sound board cfg master h exec sys (FetchOk len raw (Some instruction) tlb ∅)
    mid_exec Hptw Hloads Hrelated Hexec)
    as (txns & mid_sys & source_out & Hfetch & Hout & Hbus & Hmid).
  inversion Hout; subst source_out.
  assert (Hfind : esys_harts exec !! hid = Some h) by
    (now rewrite (runner_harts_agree _ _ Hrelated)).
  assert (Htime : clint_mtime (esys_clint exec) = clint_mtime (sys_clint sys)) by
    (now rewrite (runner_clint_agrees _ _ Hrelated)).
  unfold exec_hart_step, exec_hart_step_with_wfi_exit.
  rewrite Hfind, Hbuf, Hwait, (runner_interrupt_inputs_agree _ _ _ _ Hrelated), Htime, Hnone.
  fold cfg master. rewrite Hexec.
  destruct instruction; cbn [runner_fence_wfi_instr] in Hcovered; try contradiction.
  4: destruct (hart_priv h) eqn:Hpriv.
  5: destruct (bv_bit (csr_mstatus (hart_csr h)) mstatus_TVM_bit) eqn:Htvm.
  3: destruct (hart_priv h) eqn:Hpriv.
  all: eapply RunnerIntegerStepSound.runner_bus_clear_commit_agrees;
    [exact Hhart | | exact Hbus | exact Hmid |].
  all: try solve [
    unfold board_hart_step; unfold runner_translation_policy in Hfetch;
    destruct (vb_sail_profile board);
    first [
      eapply (StepUsing_Fence _ HartEvent (fun _ ev => ev));
        [exact Hwait | first [exact Hnone | now rewrite Hpriv] | exact Hfetch | right; exact Hbuf]
    | eapply (StepUsing_FenceI _ HartEvent (fun _ ev => ev));
        [exact Hwait | first [exact Hnone | now rewrite Hpriv] | exact Hfetch | exact Hbuf]
    | eapply (StepUsing_WFIFault _ HartEvent (fun _ ev => ev));
        [exact Hwait | first [exact Hnone | now rewrite Hpriv] | exact Hfetch | exact Hpriv]
    | eapply (StepUsing_WFI _ HartEvent (fun _ ev => ev));
        [exact Hwait | first [exact Hnone | now rewrite Hpriv] | exact Hfetch | solve [left; assumption | right; assumption]]
    | eapply (StepUsing_SFenceVMA _ HartEvent (fun _ ev => ev));
        [exact Hwait | first [exact Hnone | now rewrite Hpriv] | exact Hfetch | solve [left; assumption | right; split; assumption] | exact Hbuf]
    | eapply (StepUsing_SFenceVMAFault _ HartEvent (fun _ ev => ev));
        [exact Hwait | first [exact Hnone | now rewrite Hpriv] | exact Hfetch | solve [left; assumption | right; split; assumption]] ] ].
  all: rewrite ?RunnerIntegerStepSound.runner_set_icache_retire,
    ?RunnerIntegerStepSound.runner_set_icache_trap, ?runner_set_icache_enter_wfi; reflexivity.
Qed.

Corollary exec_sail_board_round_fence_wfi ram_size exec sys h len raw instruction tlb ic mid_exec :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0%nat in
  let master := MasterHart 0%nat in
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_state_agrees exec sys ->
  runner_active_hart0 board sys h ->
  hart_icache h = ∅ ->
  exec_fetch_instr board cfg master h exec =
    (FetchOk len raw (Some instruction) tlb ic, mid_exec) ->
  runner_fence_wfi_instr instruction ->
  runner_sail_board_round_agrees ram_size exec sys.
Proof.
  intros board cfg master Hrange Hrelated [Hhart Hbuf Hwait Hnone] Hcache Hfetch Hcovered.
  apply exec_sail_board_round_lift.
  eapply exec_hart_step_fence_wfi_sound; try eassumption.
  - now apply runner_sail_board_ptw_reads_match.
  - now apply runner_sail_board_fetch_reads_match.
Qed.
