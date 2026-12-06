(** * Runner F/D register computations refine source board steps *)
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

Definition runner_fp_computation (instruction : Instr) : Prop :=
  fp_dst_freg instruction <> None \/ fp_dst_xreg instruction <> None.

Local Lemma runner_fp_set_icache_set_csr h cs ic :
  set_icache (set_csr h cs) ic = set_csr (set_icache h ic) cs.
Proof. reflexivity. Qed.

Local Lemma runner_fp_set_icache_write_freg h rd value ic :
  set_icache (write_freg h rd value) ic = write_freg (set_icache h ic) rd value.
Proof. reflexivity. Qed.

Local Ltac runner_fp_hart_commit board Hhart Hbus Hmid source :=
  eapply RunnerIntegerStepSound.runner_bus_clear_commit_agrees;
  [exact Hhart | | exact Hbus | exact Hmid |];
  [unfold board_hart_step, runner_translation_policy in *;
   destruct (vb_sail_profile board); source
  | rewrite ?RunnerIntegerStepSound.runner_set_icache_retire,
      ?RunnerIntegerStepSound.runner_set_icache_trap,
      ?runner_fp_set_icache_set_csr, ?runner_fp_set_icache_write_freg,
      ?RunnerIntegerStepSound.runner_set_icache_write_xreg; reflexivity].

Theorem exec_hart_step_fp_compute_sound board hid exec sys h len raw instruction tlb ic fetch_exec :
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
  runner_fp_computation instruction ->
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
  unfold runner_fp_computation in Hcovered.
  destruct instruction; cbn [fp_dst_freg fp_dst_xreg] in Hcovered;
    try solve [destruct Hcovered as [Hbad|Hbad]; exfalso; apply Hbad; reflexivity].
  all: destruct (fp_enabled (hart_csr h)) eqn:Hfs; cbn [negb fp_dst_freg fp_dst_xreg].
  all: try solve [runner_fp_hart_commit board Hhart Hbus Hmid
    ltac:(eapply (StepUsing_FP_Disabled _ HartEvent (fun _ ev => ev));
      [exact Hwait | exact Hnone | exact Hfetch | reflexivity | exact Hfs]) ].
  all: try lazymatch goal with
    | |- context [eval_fp_arith_instr _ ?ins] =>
        destruct (eval_fp_arith_instr h ins) as [[flags value]|] eqn:Harith
    end.
  all: cbn beta iota zeta.
  all: try lazymatch goal with
    | |- context [eval_fp_from_int_instr _ ?ins] =>
        destruct (eval_fp_from_int_instr h ins) as [[flags value]|] eqn:Hfrom
    end.
  all: cbn beta iota zeta.
  all: try lazymatch goal with
    | |- context [eval_fp_to_int_instr _ ?ins] =>
        destruct (eval_fp_to_int_instr h ins) as [[flags value]|] eqn:Hto
    end.
  all: cbn beta iota zeta.
  all: runner_fp_hart_commit board Hhart Hbus Hmid
    ltac:(first [
      eapply (StepUsing_FP_WriteFreg _ HartEvent (fun _ ev => ev));
        [exact Hwait | exact Hnone | exact Hfetch | exact Hfs | reflexivity |
          solve [left; eassumption | right; eassumption]]
    | eapply (StepUsing_FP_WriteXreg _ HartEvent (fun _ ev => ev));
        [exact Hwait | exact Hnone | exact Hfetch | exact Hfs | reflexivity | exact Hto]
    | eapply (StepUsing_FP_IllegalRM _ HartEvent (fun _ ev => ev));
        [exact Hwait | exact Hnone | exact Hfetch | exact Hfs | exact Hcovered
         | assumption || reflexivity | assumption || reflexivity | assumption || reflexivity] ]).
Qed.

Corollary exec_sail_board_round_fp_compute ram_size exec sys h len raw instruction tlb ic fetch_exec :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0%nat in
  let master := MasterHart 0%nat in
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_state_agrees exec sys ->
  runner_active_hart0 board sys h ->
  hart_icache h = ∅ ->
  exec_fetch_instr board cfg master h exec =
    (FetchOk len raw (Some instruction) tlb ic, fetch_exec) ->
  runner_fp_computation instruction ->
  runner_sail_board_round_agrees ram_size exec sys.
Proof.
  intros board cfg master Hrange Hrelated [Hhart Hbuf Hwait Hnone] Hcache Hfetch Hcovered.
  apply exec_sail_board_round_lift.
  eapply exec_hart_step_fp_compute_sound; try eassumption.
  - now apply runner_sail_board_ptw_reads_match.
  - now apply runner_sail_board_fetch_reads_match.
Qed.
