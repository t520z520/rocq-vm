(** * Refinement of a runner STORE through fetch and the source board step *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import base gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatFlocq.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import RamChunks RunnerSystemSchedule RunnerHartInterruptSound
  RunnerSv39WalkSound RunnerTranslationSound RunnerFetchSound RunnerICacheFrame
  RunnerIntegerStepSound RunnerLoadChunksSound RunnerHartLoadSound RunnerStoreChunksSound.

Import ListNotations.
Open Scope Z_scope.

Theorem exec_hart_step_store_sound_from_access board hid exec sys h len raw w rs1 rs2 imm
    fetched_tlb fetched_ic fetch_exec out data_exec :
  let cfg := board_to_platform_cfg board hid in
  let master := MasterHart hid in
  let va := bv_add (read_xreg h rs1) imm in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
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
    (FetchOk len raw (Some (I_Store w rs1 rs2 imm)) fetched_tlb fetched_ic, fetch_exec) ->
  exec_store_scalar board cfg master (hart_csr h) (hart_priv h) [] fetched_tlb va w bytes fetch_exec =
    (out, data_exec) ->
  (forall fetch_sys, runner_state_agrees fetch_exec fetch_sys ->
    exists data_txns data_sys,
      store_scalar_using (runner_translation_policy board) cfg (hart_csr h) (hart_priv h) []
        fetched_tlb va w bytes data_txns out /\
      bus_txns_step (bus_route_step board master) data_txns fetch_sys data_sys /\
      runner_state_agrees data_exec data_sys) ->
  exists next, sys_silent_steps board sys next /\
    runner_state_agrees (exec_hart_step board hid exec) next.
Proof.
  intros cfg master va bytes Hptw Hstores Hrelated Hhart Hcache Hbuf Hwait Hnone Hexec_fetch Hexec_store Haccess.
  pose proof (exec_fetch_instr_preserves_icache _ _ _ _ _ _ _ _ _ _ _ Hexec_fetch) as Hic.
  rewrite Hcache in Hic. subst fetched_ic.
  destruct (exec_fetch_instr_sound board cfg master h exec sys
    (FetchOk len raw (Some (I_Store w rs1 rs2 imm)) fetched_tlb ∅)
    fetch_exec Hptw Hstores Hrelated Hexec_fetch)
    as (fetch_txns & fetch_sys & source_out & Hfetch & Hout & Hfetch_bus & Hfetch_related).
  inversion Hout as [len' raw' decoded' tlb' ic' source_ic|]; subst source_out.
  destruct (Haccess fetch_sys Hfetch_related)
    as (data_txns & data_sys & Hstore & Hdata_bus & Hdata_related).
  assert (Hbus : bus_txns_step (bus_route_step board master)
    (fetch_txns ++ data_txns) sys data_sys) by (eapply bus_txns_step_append; eassumption).
  assert (Hfind : esys_harts exec !! hid = Some h) by
    (now rewrite (runner_harts_agree _ _ Hrelated)).
  assert (Htime : clint_mtime (esys_clint exec) = clint_mtime (sys_clint sys)) by
    (now rewrite (runner_clint_agrees _ _ Hrelated)).
  unfold exec_hart_step, exec_hart_step_with_wfi_exit.
  rewrite Hfind, Hbuf, Hwait, (runner_interrupt_inputs_agree _ _ _ _ Hrelated), Htime, Hnone.
  fold cfg master. rewrite Hexec_fetch. cbn beta iota zeta.
  fold va bytes. rewrite Hexec_store.
  rewrite <- Hbuf in Hstore.
  destruct out as [buffer next_tlb|exc fault_va buffer next_tlb].
  all: eapply RunnerIntegerStepSound.runner_bus_clear_commit_agrees;
    [exact Hhart | | exact Hbus | exact Hdata_related |].
  all: try solve [
    unfold board_hart_step; unfold runner_translation_policy in Hfetch, Hstore;
    destruct (vb_sail_profile board);
    first [
      eapply (StepUsing_Store _ HartEvent (fun _ ev => ev));
        [exact Hwait | exact Hnone | exact Hfetch | exact Hstore]
    | eapply (StepUsing_StoreFault _ HartEvent (fun _ ev => ev));
        [exact Hwait | exact Hnone | exact Hfetch | exact Hstore] ] ].
  - rewrite RunnerIntegerStepSound.runner_set_icache_retire. reflexivity.
  - rewrite RunnerIntegerStepSound.runner_set_icache_trap. reflexivity.
Qed.

Theorem exec_hart_step_legacy_store_sound board hid exec sys h len raw w rs1 rs2 imm
    fetched_tlb fetched_ic fetch_exec out data_exec :
  let cfg := board_to_platform_cfg board hid in
  let master := MasterHart hid in
  let va := bv_add (read_xreg h rs1) imm in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  runner_ptw_reads_match board master ->
  runner_fetch_reads_match board master ->
  runner_state_agrees exec sys ->
  sys_harts sys !! hid = Some h ->
  hart_icache h = ∅ ->
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys hid)
    (clint_mtime (sys_clint sys)) = None ->
  (cfg_sail_scalar_access cfg && negb (is_aligned va w)) = false ->
  runner_store_chunks_profile board cfg master (hart_csr h) (hart_priv h) []
    (split_access_chunks va w) ->
  exec_fetch_instr board cfg master h exec =
    (FetchOk len raw (Some (I_Store w rs1 rs2 imm)) fetched_tlb fetched_ic, fetch_exec) ->
  exec_store_scalar board cfg master (hart_csr h) (hart_priv h) [] fetched_tlb va w bytes fetch_exec =
    (out, data_exec) ->
  exists next, sys_silent_steps board sys next /\
    runner_state_agrees (exec_hart_step board hid exec) next.
Proof.
  intros cfg master va bytes Hptw Hstores Hrelated Hhart Hcache Hbuf Hwait Hnone
    Hlegacy Hprofile Hexec_fetch Hexec_store.
  eapply exec_hart_step_store_sound_from_access; try eassumption.
  intros fetch_sys Hfetch_related.
  eapply exec_store_scalar_legacy_sound;
    [exact Hlegacy | exact Hptw | exact Hprofile | exact Hfetch_related | exact Hexec_store].
Qed.

Corollary exec_sail_board_hart_step_legacy_ram_store_sound ram_size hid exec sys h len raw w
    rs1 rs2 imm fetched_tlb fetched_ic fetch_exec out data_exec :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let master := MasterHart hid in
  let va := bv_add (read_xreg h rs1) imm in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_state_agrees exec sys ->
  sys_harts sys !! hid = Some h ->
  hart_icache h = ∅ ->
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys hid)
    (clint_mtime (sys_clint sys)) = None ->
  (cfg_sail_scalar_access cfg && negb (is_aligned va w)) = false ->
  Forall (runner_store_chunk_ram_only board cfg master (hart_csr h) (hart_priv h))
    (split_access_chunks va w) ->
  exec_fetch_instr board cfg master h exec =
    (FetchOk len raw (Some (I_Store w rs1 rs2 imm)) fetched_tlb fetched_ic, fetch_exec) ->
  exec_store_scalar board cfg master (hart_csr h) (hart_priv h) [] fetched_tlb va w bytes fetch_exec =
    (out, data_exec) ->
  exists next, sys_silent_steps board sys next /\
    runner_state_agrees (exec_hart_step board hid exec) next.
Proof.
  intros board cfg master va bytes Hrange Hrelated Hhart Hcache Hbuf Hwait Hnone Hlegacy Hram Hfetch Hstore.
  eapply exec_hart_step_legacy_store_sound; try eassumption.
  - now apply runner_sail_board_ptw_reads_match.
  - now apply runner_sail_board_fetch_reads_match.
  - now apply RunnerStoreRamOnly.
Qed.
