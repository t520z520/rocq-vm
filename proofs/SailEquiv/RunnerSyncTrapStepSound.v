(** * Runner ECALL, EBREAK, MRET, and SRET follow the source board rules *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import base gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import Ast CSR Hart FloatFlocq.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import RunnerSystemSchedule RunnerHartInterruptSound
  RunnerSv39WalkSound RunnerTranslationSound RunnerFetchSound RunnerICacheFrame
  RunnerIntegerStepSound RunnerLoadChunksSound RunnerHartLoadSound RunnerSailCoveredRounds.

Import ListNotations.
Open Scope Z_scope.

Definition runner_sync_trap_instr (instruction : Instr) : Prop :=
  match instruction with
  | I_ECall | I_EBreak | I_MRet | I_SRet => True
  | _ => False
  end.

Theorem exec_hart_step_sync_trap_sound board hid exec sys h len raw instruction tlb ic fetch_exec :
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
    (FetchOk len raw (Some instruction) tlb ic, fetch_exec) ->
  runner_sync_trap_instr instruction ->
  exists next, sys_silent_steps board sys next /\
    runner_state_agrees (exec_hart_step board hid exec) next.
Proof.
  intros cfg master Hptw Hloads Hrelated Hhart Hcache Hbuf Hwait Hnone Hexec Hcovered.
  pose proof (exec_fetch_instr_preserves_icache _ _ _ _ _ _ _ _ _ _ _ Hexec) as Hic.
  rewrite Hcache in Hic. subst ic.
  destruct (exec_fetch_instr_sound board cfg master h exec sys (FetchOk len raw (Some instruction) tlb ∅)
    fetch_exec Hptw Hloads Hrelated Hexec)
    as (txns & fetch_sys & source_out & Hfetch & Hout & Hbus & Hmid).
  inversion Hout; subst source_out.
  assert (Hfind : esys_harts exec !! hid = Some h) by
    (now rewrite (runner_harts_agree _ _ Hrelated)).
  assert (Htime : clint_mtime (esys_clint exec) = clint_mtime (sys_clint sys)) by
    (now rewrite (runner_clint_agrees _ _ Hrelated)).
  unfold exec_hart_step, exec_hart_step_with_wfi_exit.
  rewrite Hfind, Hbuf, Hwait, (runner_interrupt_inputs_agree _ _ _ _ Hrelated), Htime, Hnone.
  fold cfg master. rewrite Hexec.
  destruct instruction; cbn [runner_sync_trap_instr] in Hcovered; try contradiction.
  4: destruct (hart_priv h) eqn:Hpriv.
  5: destruct (bv_bit (csr_mstatus (hart_csr h)) mstatus_TSR_bit) eqn:Htsr.
  3: destruct (hart_priv h) eqn:Hpriv.
  all: eapply RunnerIntegerStepSound.runner_bus_clear_commit_agrees;
    [exact Hhart | | exact Hbus | exact Hmid |].
  all: try solve [
    unfold board_hart_step, runner_translation_policy in *;
    destruct (vb_sail_profile board);
    first [
      eapply (StepUsing_ECall _ HartEvent (fun _ ev => ev));
        [exact Hwait | exact Hnone | exact Hfetch]
    | eapply (StepUsing_EBreak _ HartEvent (fun _ ev => ev));
        [exact Hwait | exact Hnone | exact Hfetch]
    | eapply (StepUsing_MRET _ HartEvent (fun _ ev => ev));
        [exact Hwait | now rewrite Hpriv | exact Hfetch | exact Hpriv]
    | eapply (StepUsing_SRET _ HartEvent (fun _ ev => ev));
        [exact Hwait | now rewrite Hpriv | exact Hfetch |
          solve [left; assumption | right; split; assumption]]
    | eapply (StepUsing_XRetFault _ HartEvent (fun _ ev => ev));
        [exact Hwait | now rewrite Hpriv | exact Hfetch |
          solve [left; split; [reflexivity | congruence]
                | right; split; [reflexivity | first [left; assumption | right; split; assumption]]] ] ] ].
  all: rewrite ?RunnerIntegerStepSound.runner_set_icache_trap, ?Hbuf.
  all: first [reflexivity | destruct (exec_mret (hart_csr h)) as [[priv pc] cs]; reflexivity
             | destruct (exec_sret (hart_csr h)) as [[priv pc] cs]; reflexivity].
Qed.

Corollary exec_sail_board_round_sync_trap ram_size exec sys h len raw instruction tlb ic fetch_exec :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0%nat in
  let master := MasterHart 0%nat in
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_state_agrees exec sys ->
  runner_active_hart0 board sys h ->
  hart_icache h = ∅ ->
  exec_fetch_instr board cfg master h exec =
    (FetchOk len raw (Some instruction) tlb ic, fetch_exec) ->
  runner_sync_trap_instr instruction ->
  runner_sail_board_round_agrees ram_size exec sys.
Proof.
  intros board cfg master Hrange Hrelated [Hhart Hbuf Hwait Hnone] Hcache Hfetch Hcovered.
  apply exec_sail_board_round_lift.
  eapply exec_hart_step_sync_trap_sound; try eassumption.
  - now apply runner_sail_board_ptw_reads_match.
  - now apply runner_sail_board_fetch_reads_match.
Qed.
