(** * Runner floating loads and stores refine source board steps *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import base gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatFlocq.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import RamChunks RunnerSystemSchedule RunnerHartInterruptSound
  RunnerSv39WalkSound RunnerTranslationSound RunnerFetchSound RunnerICacheFrame RunnerIntegerStepSound
  RunnerLoadChunksSound RunnerHartLoadSound RunnerStoreChunksSound RunnerScalarReadRangesSound
  RunnerScalarWriteRangesSound RunnerFpComputeSound RunnerSailCoveredRounds.

Import ListNotations.
Open Scope Z_scope.

Theorem exec_hart_step_fload_sound_from_access board hid exec sys h len raw fw frd rs imm
    fetched_tlb fetched_ic fetch_exec out sbuf' data_exec :
  let cfg := board_to_platform_cfg board hid in
  let master := MasterHart hid in
  let w := match fw with Fp32 => W4 | Fp64 => W8 end in
  let va := bv_add (read_xreg h rs) imm in
  runner_ptw_reads_match board master ->
  runner_fetch_reads_match board master ->
  runner_state_agrees exec sys ->
  sys_harts sys !! hid = Some h ->
  hart_icache h = ∅ ->
  hart_sbuf h = [] ->
  hart_wait h = false ->
  fp_enabled (hart_csr h) = true ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys hid)
    (clint_mtime (sys_clint sys)) = None ->
  exec_fetch_instr board cfg master h exec =
    (FetchOk len raw (Some (I_FLoad fw frd rs imm)) fetched_tlb fetched_ic, fetch_exec) ->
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
  intros cfg master w va Hptw Hloads Hrelated Hhart Hcache Hbuf Hwait Hfs Hnone Hexec_fetch Hexec_load Haccess.
  pose proof (exec_fetch_instr_preserves_icache _ _ _ _ _ _ _ _ _ _ _ Hexec_fetch) as Hic.
  rewrite Hcache in Hic. subst fetched_ic.
  destruct (exec_fetch_instr_sound board cfg master h exec sys
    (FetchOk len raw (Some (I_FLoad fw frd rs imm)) fetched_tlb ∅)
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
  rewrite Hfs. cbn [negb]. fold w va. rewrite Hexec_load.
  rewrite <- Hbuf in Hload.
  destruct out as [bytes next_tlb|exc fault_va next_tlb].
  all: eapply RunnerIntegerStepSound.runner_bus_clear_commit_agrees;
    [exact Hhart | | exact Hbus | exact Hdata_related |].
  all: try solve [
    unfold board_hart_step; unfold runner_translation_policy in Hfetch, Hload;
    destruct (vb_sail_profile board);
    first [
      eapply (StepUsing_FP_Load _ HartEvent (fun _ ev => ev));
        [exact Hwait | exact Hnone | exact Hfetch | exact Hfs | exact Hload]
    | eapply (StepUsing_FP_LoadFault _ HartEvent (fun _ ev => ev));
        [exact Hwait | exact Hnone | exact Hfetch | exact Hfs | exact Hload] ] ].
  - rewrite RunnerIntegerStepSound.runner_set_icache_retire,
      RunnerFpComputeSound.runner_fp_set_icache_write_freg, <- Hbuf. reflexivity.
  - rewrite RunnerIntegerStepSound.runner_set_icache_trap, <- Hbuf. reflexivity.
Qed.

Theorem exec_hart_step_fstore_sound_from_access board hid exec sys h len raw fw rs1 frs2 imm
    fetched_tlb fetched_ic fetch_exec out data_exec :
  let cfg := board_to_platform_cfg board hid in
  let master := MasterHart hid in
  let w := match fw with Fp32 => W4 | Fp64 => W8 end in
  let va := bv_add (read_xreg h rs1) imm in
  let bytes := word_to_le_bytes w (read_freg h frs2) in
  runner_ptw_reads_match board master ->
  runner_fetch_reads_match board master ->
  runner_state_agrees exec sys ->
  sys_harts sys !! hid = Some h ->
  hart_icache h = ∅ ->
  hart_sbuf h = [] ->
  hart_wait h = false ->
  fp_enabled (hart_csr h) = true ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys hid)
    (clint_mtime (sys_clint sys)) = None ->
  exec_fetch_instr board cfg master h exec =
    (FetchOk len raw (Some (I_FStore fw rs1 frs2 imm)) fetched_tlb fetched_ic, fetch_exec) ->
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
  intros cfg master w va bytes Hptw Hstores Hrelated Hhart Hcache Hbuf Hwait Hfs Hnone Hexec_fetch Hexec_store Haccess.
  pose proof (exec_fetch_instr_preserves_icache _ _ _ _ _ _ _ _ _ _ _ Hexec_fetch) as Hic.
  rewrite Hcache in Hic. subst fetched_ic.
  destruct (exec_fetch_instr_sound board cfg master h exec sys
    (FetchOk len raw (Some (I_FStore fw rs1 frs2 imm)) fetched_tlb ∅)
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
  rewrite Hfs. cbn [negb]. fold w va bytes. rewrite Hexec_store.
  rewrite <- Hbuf in Hstore.
  destruct out as [buffer next_tlb|exc fault_va buffer next_tlb].
  all: eapply RunnerIntegerStepSound.runner_bus_clear_commit_agrees;
    [exact Hhart | | exact Hbus | exact Hdata_related |].
  all: try solve [
    unfold board_hart_step; unfold runner_translation_policy in Hfetch, Hstore;
    destruct (vb_sail_profile board);
    first [
      eapply (StepUsing_FP_Store _ HartEvent (fun _ ev => ev));
        [exact Hwait | exact Hnone | exact Hfetch | exact Hfs | exact Hstore]
    | eapply (StepUsing_FP_StoreFault _ HartEvent (fun _ ev => ev));
        [exact Hwait | exact Hnone | exact Hfetch | exact Hfs | exact Hstore] ] ].
  - rewrite RunnerIntegerStepSound.runner_set_icache_retire. reflexivity.
  - rewrite RunnerIntegerStepSound.runner_set_icache_trap. reflexivity.
Qed.


Lemma exec_hart_step_fp_disabled_sound board hid exec sys h len raw instruction tlb ic fetch_exec :
  let cfg := board_to_platform_cfg board hid in
  let master := MasterHart hid in
  runner_ptw_reads_match board master ->
  runner_fetch_reads_match board master ->
  runner_state_agrees exec sys ->
  sys_harts sys !! hid = Some h ->
  hart_icache h = ∅ ->
  hart_sbuf h = [] ->
  hart_wait h = false ->
  fp_enabled (hart_csr h) = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys hid)
    (clint_mtime (sys_clint sys)) = None ->
  exec_fetch_instr board cfg master h exec =
    (FetchOk len raw (Some instruction) tlb ic, fetch_exec) ->
  is_fp_instr instruction = true ->
  exists next, sys_silent_steps board sys next /\
    runner_state_agrees (exec_hart_step board hid exec) next.
Proof.
  intros cfg master Hptw Hloads Hrelated Hhart Hcache Hbuf Hwait Hdisabled Hnone Hexec Hfp.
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
  destruct instruction; cbn [is_fp_instr] in Hfp; try discriminate.
  all: cbn beta iota zeta; rewrite Hdisabled; cbn [negb].
  all: eapply RunnerIntegerStepSound.runner_bus_clear_commit_agrees;
    [exact Hhart | | exact Hbus | exact Hmid |].
  all: try solve [
    unfold board_hart_step, runner_translation_policy in *;
    destruct (vb_sail_profile board);
    (eapply (StepUsing_FP_Disabled _ HartEvent (fun _ ev => ev));
      [exact Hwait | exact Hnone | exact Hfetch | exact Hfp | exact Hdisabled]) ].
  all: rewrite RunnerIntegerStepSound.runner_set_icache_trap; reflexivity.
Qed.

Theorem exec_sail_board_round_fload ram_size exec sys h len raw fw frd rs imm tlb ic fetch_exec :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0%nat in
  let master := MasterHart 0%nat in
  let w := match fw with Fp32 => W4 | Fp64 => W8 end in
  let va := bv_add (read_xreg h rs) imm in
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_state_agrees exec sys ->
  runner_active_hart0 board sys h ->
  hart_icache h = ∅ ->
  exec_fetch_instr board cfg master h exec =
    (FetchOk len raw (Some (I_FLoad fw frd rs imm)) tlb ic, fetch_exec) ->
  runner_sail_board_round_agrees ram_size exec sys.
Proof.
  intros board cfg master w va Hrange Hrelated [Hhart Hbuf Hwait Hnone] Hcache Hfetch.
  pose proof (runner_sail_board_ptw_reads_match ram_size master Hrange) as Hptw.
  pose proof (runner_sail_board_fetch_reads_match ram_size master Hrange) as Hfetches.
  pose proof (runner_sail_board_data_reads_match ram_size master Hrange) as Hreads.
  apply exec_sail_board_round_lift.
  destruct (fp_enabled (hart_csr h)) eqn:Hfs.
  2: { eapply exec_hart_step_fp_disabled_sound; try eassumption. reflexivity. }
  destruct (exec_load_scalar board cfg master (hart_csr h) (hart_priv h) [] tlb va w fetch_exec)
    as [[out sbuf'] data_exec] eqn:Hload.
  eapply exec_hart_step_fload_sound_from_access; try eassumption.
  intros fetch_sys Hmid.
  destruct (cfg_sail_scalar_access cfg && negb (is_aligned va w)) eqn:Hswitch.
  - eapply exec_load_scalar_ranges_sound;
      [exact Hswitch | exact Hptw | exact Hreads | apply runner_empty_scalar_read_buffer_compatible
       | exact Hmid | exact Hload].
  - eapply exec_load_scalar_legacy_sound;
      [exact Hswitch | exact Hptw | exact Hreads | apply runner_empty_load_buffer_compatible
       | exact Hmid | exact Hload].
Qed.

Theorem exec_sail_board_round_fstore ram_size exec sys h len raw fw rs1 frs2 imm tlb ic fetch_exec :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0%nat in
  let master := MasterHart 0%nat in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let w := match fw with Fp32 => W4 | Fp64 => W8 end in
  let va := bv_add (read_xreg h rs1) imm in
  let bytes := word_to_le_bytes w (read_freg h frs2) in
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_state_agrees exec sys ->
  runner_active_hart0 board sys h ->
  hart_icache h = ∅ ->
  (fp_enabled cs = true ->
    if cfg_sail_scalar_access cfg && negb (is_aligned va w) then
      runner_scalar_write_ranges_compatible board cfg master cs priv
        (scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccStore)) va w) bytes
    else runner_store_chunks_profile board cfg master cs priv [] (split_access_chunks va w)) ->
  exec_fetch_instr board cfg master h exec =
    (FetchOk len raw (Some (I_FStore fw rs1 frs2 imm)) tlb ic, fetch_exec) ->
  runner_sail_board_round_agrees ram_size exec sys.
Proof.
  intros board cfg master cs priv w va bytes Hrange Hrelated [Hhart Hbuf Hwait Hnone] Hcache Hprofile Hfetch.
  pose proof (runner_sail_board_ptw_reads_match ram_size master Hrange) as Hptw.
  pose proof (runner_sail_board_fetch_reads_match ram_size master Hrange) as Hfetches.
  apply exec_sail_board_round_lift.
  destruct (fp_enabled cs) eqn:Hfs.
  2: { eapply exec_hart_step_fp_disabled_sound; try eassumption. reflexivity. }
  destruct (exec_store_scalar board cfg master cs priv [] tlb va w bytes fetch_exec)
    as [out data_exec] eqn:Hstore.
  eapply exec_hart_step_fstore_sound_from_access; try eassumption.
  intros fetch_sys Hmid.
  specialize (Hprofile eq_refl).
  destruct (cfg_sail_scalar_access cfg && negb (is_aligned va w)) eqn:Hswitch.
  - eapply exec_store_scalar_ranges_sound;
      [exact Hswitch | exact Hrange | exact Hptw | constructor | exact Hprofile | exact Hmid | exact Hstore].
  - eapply exec_store_scalar_legacy_sound;
      [exact Hswitch | exact Hptw | exact Hprofile | exact Hmid | exact Hstore].
Qed.
