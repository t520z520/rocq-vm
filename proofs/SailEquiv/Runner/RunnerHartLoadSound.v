(** * Refinement of a runner LOAD through fetch and the source board step *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import base gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatFlocq.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import RamChunks RunnerSystemSchedule RunnerHartInterruptSound
  RunnerSv39WalkSound RunnerTranslationSound RunnerFetchSound RunnerICacheFrame
  RunnerIntegerStepSound RunnerLoadChunksSound RunnerSailBoardBusSound.

Import ListNotations.
Open Scope Z_scope.

Theorem exec_hart_step_load_sound_from_access board hid exec sys h len raw w signed rd rs imm
    fetched_tlb fetched_ic fetch_exec out sbuf' data_exec :
  let cfg := board_to_platform_cfg board hid in
  let master := MasterHart hid in
  let va := bv_add (read_xreg h rs) imm in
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
    (FetchOk len raw (Some (I_Load w signed rd rs imm)) fetched_tlb fetched_ic, fetch_exec) ->
  exec_load_scalar board cfg master (hart_csr h) (hart_priv h) [] fetched_tlb va w fetch_exec =
    (out, sbuf', data_exec) ->
  (forall fetch_sys, runner_state_agrees fetch_exec fetch_sys ->
    exists data_txns data_sys,
      load_scalar_using (runner_translation_policy board) cfg (hart_csr h) (hart_priv h) []
        fetched_tlb va w data_txns out /\
      bus_txns_step (bus_route_step board master) data_txns fetch_sys data_sys /\
      runner_state_agrees data_exec data_sys /\
      sbuf' = []) ->
  exists next, sys_silent_steps board sys next /\
    runner_state_agrees (exec_hart_step board hid exec) next.
Proof.
  intros cfg master va Hptw Hloads Hrelated Hhart Hcache Hbuf Hwait Hnone Hexec_fetch Hexec_load Haccess.
  pose proof (exec_fetch_instr_preserves_icache _ _ _ _ _ _ _ _ _ _ _ Hexec_fetch) as Hic.
  rewrite Hcache in Hic. subst fetched_ic.
  destruct (exec_fetch_instr_sound board cfg master h exec sys
    (FetchOk len raw (Some (I_Load w signed rd rs imm)) fetched_tlb ∅)
    fetch_exec Hptw Hloads Hrelated Hexec_fetch)
    as (fetch_txns & fetch_sys & source_out & Hfetch & Hout & Hfetch_bus & Hfetch_related).
  inversion Hout as [len' raw' decoded' tlb' ic' source_ic|]; subst source_out.
  destruct (Haccess fetch_sys Hfetch_related)
    as (data_txns & data_sys & Hload & Hdata_bus & Hdata_related & Hsbuf').
  subst sbuf'.
  assert (Hbus : bus_txns_step (bus_route_step board master)
    (fetch_txns ++ data_txns) sys data_sys) by (eapply bus_txns_step_append; eassumption).
  assert (Hfind : esys_harts exec !! hid = Some h) by
    (now rewrite (runner_harts_agree _ _ Hrelated)).
  assert (Htime : clint_mtime (esys_clint exec) = clint_mtime (sys_clint sys)) by
    (now rewrite (runner_clint_agrees _ _ Hrelated)).
  unfold exec_hart_step, exec_hart_step_with_wfi_exit.
  rewrite Hfind, Hbuf, Hwait, (runner_interrupt_inputs_agree _ _ _ _ Hrelated), Htime, Hnone.
  fold cfg master. rewrite Hexec_fetch. cbn beta iota zeta.
  fold va. rewrite Hexec_load.
  rewrite <- Hbuf in Hload.
  destruct out as [bytes next_tlb|exc fault_va next_tlb].
  all: eapply RunnerIntegerStepSound.runner_bus_clear_commit_agrees;
    [exact Hhart | | exact Hbus | exact Hdata_related |].
  all: try solve [
    unfold board_hart_step; unfold runner_translation_policy in Hfetch, Hload;
    destruct (vb_sail_profile board);
    first [
      eapply (StepUsing_Load _ HartEvent (fun _ ev => ev));
        [exact Hwait | exact Hnone | exact Hfetch | exact Hload]
    | eapply (StepUsing_LoadFault _ HartEvent (fun _ ev => ev));
        [exact Hwait | exact Hnone | exact Hfetch | exact Hload] ] ].
  - rewrite RunnerIntegerStepSound.runner_set_icache_retire,
      RunnerIntegerStepSound.runner_set_icache_write_xreg, <- Hbuf. reflexivity.
  - rewrite RunnerIntegerStepSound.runner_set_icache_trap, <- Hbuf. reflexivity.
Qed.

Theorem exec_hart_step_legacy_load_sound board hid exec sys h len raw w signed rd rs imm
    fetched_tlb fetched_ic fetch_exec out sbuf' data_exec :
  let cfg := board_to_platform_cfg board hid in
  let master := MasterHart hid in
  let va := bv_add (read_xreg h rs) imm in
  runner_ptw_reads_match board master ->
  runner_fetch_reads_match board master ->
  runner_data_reads_match board master ->
  runner_state_agrees exec sys ->
  sys_harts sys !! hid = Some h ->
  hart_icache h = ∅ ->
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys hid)
    (clint_mtime (sys_clint sys)) = None ->
  (cfg_sail_scalar_access cfg && negb (is_aligned va w)) = false ->
  exec_fetch_instr board cfg master h exec =
    (FetchOk len raw (Some (I_Load w signed rd rs imm)) fetched_tlb fetched_ic, fetch_exec) ->
  exec_load_scalar board cfg master (hart_csr h) (hart_priv h) [] fetched_tlb va w fetch_exec =
    (out, sbuf', data_exec) ->
  exists next, sys_silent_steps board sys next /\
    runner_state_agrees (exec_hart_step board hid exec) next.
Proof.
  intros cfg master va Hptw Hloads Hreads Hrelated Hhart Hcache Hbuf Hwait Hnone
    Hlegacy Hexec_fetch Hexec_load.
  eapply exec_hart_step_load_sound_from_access; try eassumption.
  intros fetch_sys Hfetch_related.
  eapply exec_load_scalar_legacy_sound; [exact Hlegacy | exact Hptw | exact Hreads | | |].
  - apply runner_empty_load_buffer_compatible.
  - exact Hfetch_related.
  - exact Hexec_load.
Qed.

Lemma runner_sail_board_fetch_reads_match ram_size master :
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_fetch_reads_match (sail_rva20s64_board_config ram_size) master.
Proof.
  intros Hrange pa exec sys resp exec' Hrelated Hrun.
  eapply runner_sail_board_load_route_sound; eassumption.
Qed.

Corollary exec_sail_board_hart_step_legacy_load_sound ram_size hid exec sys h len raw w signed
    rd rs imm fetched_tlb fetched_ic fetch_exec out sbuf' data_exec :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let master := MasterHart hid in
  let va := bv_add (read_xreg h rs) imm in
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_state_agrees exec sys ->
  sys_harts sys !! hid = Some h ->
  hart_icache h = ∅ ->
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys hid)
    (clint_mtime (sys_clint sys)) = None ->
  (cfg_sail_scalar_access cfg && negb (is_aligned va w)) = false ->
  exec_fetch_instr board cfg master h exec =
    (FetchOk len raw (Some (I_Load w signed rd rs imm)) fetched_tlb fetched_ic, fetch_exec) ->
  exec_load_scalar board cfg master (hart_csr h) (hart_priv h) [] fetched_tlb va w fetch_exec =
    (out, sbuf', data_exec) ->
  exists next, sys_silent_steps board sys next /\
    runner_state_agrees (exec_hart_step board hid exec) next.
Proof.
  intros board cfg master va Hrange Hrelated Hhart Hcache Hbuf Hwait Hnone Hlegacy Hfetch Hload.
  eapply exec_hart_step_legacy_load_sound; try eassumption.
  - now apply runner_sail_board_ptw_reads_match.
  - now apply runner_sail_board_fetch_reads_match.
  - now apply runner_sail_board_data_reads_match.
Qed.
