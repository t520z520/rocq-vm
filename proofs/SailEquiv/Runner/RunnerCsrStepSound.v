(** * Runner CSR register and immediate instructions refine source board steps *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import base gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import Ast CSR Hart FloatFlocq.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import RunnerSystemSchedule RunnerHartInterruptSound
  RunnerSv39WalkSound RunnerFetchSound RunnerICacheFrame RunnerTranslationSound
  RunnerIntegerStepSound RunnerLoadChunksSound RunnerHartLoadSound RunnerSailCoveredRounds.

Import ListNotations.
Open Scope Z_scope.

Inductive runner_csr_source :=
| RunnerCsrReg (rs1 : reg_id)
| RunnerCsrImm (uimm : bv 5).

Definition runner_csr_decoded op rd csr (source : runner_csr_source) : Instr :=
  match source with
  | RunnerCsrReg rs1 => I_CSRReg op rd rs1 csr
  | RunnerCsrImm uimm => I_CSRImm op rd uimm csr
  end.

Local Lemma runner_set_icache_retire_csr old_cs csr do_write h pc ic :
  set_icache (retire_csr_to old_cs csr do_write h pc) ic =
  retire_csr_to old_cs csr do_write (set_icache h ic) pc.
Proof. reflexivity. Qed.

Local Ltac runner_csr_commit board Hhart Hbus Hmid source :=
  eapply RunnerIntegerStepSound.runner_bus_clear_commit_agrees;
  [exact Hhart | | exact Hbus | exact Hmid |];
  [unfold board_hart_step; unfold runner_translation_policy in *;
   destruct (vb_sail_profile board); source
  |rewrite ?runner_set_icache_retire_csr, ?RunnerIntegerStepSound.runner_set_icache_write_xreg,
     ?RunnerIntegerStepSound.runner_set_icache_trap; reflexivity].

Local Ltac runner_csr_operand :=
  solve [left; eexists; repeat split; reflexivity | right; eexists; repeat split; reflexivity].

Theorem exec_hart_step_csr_sound board hid exec sys h len raw op rd csr source tlb ic fetch_exec :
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
    (FetchOk len raw (Some (runner_csr_decoded op rd csr source)) tlb ic, fetch_exec) ->
  exists next, sys_silent_steps board sys next /\
    runner_state_agrees (exec_hart_step board hid exec) next.
Proof.
  intros cfg master Hptw Hloads Hrelated Hhart Hcache Hbuf Hwait Hnone Hexec.
  pose proof (exec_fetch_instr_preserves_icache _ _ _ _ _ _ _ _ _ _ _ Hexec) as Hic.
  rewrite Hcache in Hic. subst ic.
  destruct (exec_fetch_instr_sound board cfg master h exec sys
    (FetchOk len raw (Some (runner_csr_decoded op rd csr source)) tlb ∅)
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
  destruct source as [rs1|uimm]; cbn [runner_csr_decoded] in *; cbn beta iota zeta.
  1: pose (operand := rs1); set (src := read_xreg h rs1).
  2: pose (operand := uimm); set (src := zext64 uimm).
  all: let opnd := eval unfold operand in operand in
    set (do_write := match op with CsrRW => true | _ => negb (bool_decide (bv_unsigned opnd = 0)) end).
  all: set (do_read := match op with CsrRW => negb (bool_decide (bv_unsigned rd = 0)) | _ => true end).
  all: set (read_csr := csr_read cfg (hart_csr h) (hart_priv h) (derive_irqs board sys hid)
    (clint_mtime (sys_clint sys)) csr).
  all: destruct (if do_read then read_csr else Some (Z_to_bv 64 0)) as [old|] eqn:Hread.
  all: try solve [
    assert (Hread_fault : do_read = true /\ read_csr = None) by
      (destruct do_read; [auto|discriminate]);
    runner_csr_commit board Hhart Hbus Hmid
      ltac:(eapply (StepUsing_CSRFault _ HartEvent (fun _ ev => ev)) with (src_v := src) (do_write := do_write);
        [exact Hwait | exact Hnone | exact Hfetch | runner_csr_operand | now left]) ].
  all: assert (Hold : if do_read then read_csr = Some old else old = Z_to_bv 64 0) by
    (destruct do_read; [exact Hread | now injection Hread]).
  all: set (new := match op with CsrRW => src | CsrRS => bv_or old src | CsrRC => bv_and old (bv_not src) end).
  all: destruct (if do_write then csr_write (hart_csr h) (hart_priv h) csr new else Some (hart_csr h))
    as [cs'|] eqn:Hwrite.
  all: try solve [
    assert (Hwrite_fault : do_write = true /\ csr_write (hart_csr h) (hart_priv h) csr new = None) by
      (destruct do_write; [auto|discriminate]);
    runner_csr_commit board Hhart Hbus Hmid
      ltac:(eapply (StepUsing_CSRFault _ HartEvent (fun _ ev => ev)) with (src_v := src) (do_write := do_write);
        [exact Hwait | exact Hnone | exact Hfetch | runner_csr_operand |];
        right; split; [exact (proj1 Hwrite_fault) |];
        exists old; split; [exact Hold | exact (proj2 Hwrite_fault)]) ].
  all: assert (Hwritten : if do_write then csr_write (hart_csr h) (hart_priv h) csr new = Some cs'
      else cs' = hart_csr h) by (destruct do_write; [exact Hwrite | now injection Hwrite]).
  all: runner_csr_commit board Hhart Hbus Hmid
    ltac:(eapply (StepUsing_CSR _ HartEvent (fun _ ev => ev))
      with (src_v := src) (do_write := do_write) (old_v := old) (cs' := cs');
      [exact Hwait | exact Hnone | exact Hfetch | runner_csr_operand | exact Hold | exact Hwritten]).
Qed.

Corollary exec_sail_board_round_csr ram_size exec sys h len raw op rd csr source tlb ic fetch_exec :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0%nat in
  let master := MasterHart 0%nat in
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_state_agrees exec sys ->
  runner_active_hart0 board sys h ->
  hart_icache h = ∅ ->
  exec_fetch_instr board cfg master h exec =
    (FetchOk len raw (Some (runner_csr_decoded op rd csr source)) tlb ic, fetch_exec) ->
  runner_sail_board_round_agrees ram_size exec sys.
Proof.
  intros board cfg master Hrange Hrelated [Hhart Hbuf Hwait Hnone] Hcache Hfetch.
  apply exec_sail_board_round_lift.
  eapply exec_hart_step_csr_sound; try eassumption.
  - now apply runner_sail_board_ptw_reads_match.
  - now apply runner_sail_board_fetch_reads_match.
Qed.
