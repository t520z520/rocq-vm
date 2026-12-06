(** * Refinement of a covered executable Sail board round *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import base gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatFlocq.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import RunnerSystemSchedule RunnerHartInterruptSound
  RunnerHartDrainSound RunnerSailCoveredRounds RunnerFetchSound RunnerTranslationSound
  RunnerLoadChunksSound RunnerStoreChunksSound RunnerHartLoadSound RunnerHartStoreSound
  RunnerScalarReadRangesSound RunnerScalarWriteRangesSound RunnerIntegerStepSound
  RunnerFenceWfiSound RunnerSyncTrapStepSound RunnerCsrStepSound RunnerAtomicStepSound
  RunnerFpComputeSound RunnerFpMemorySound.

Import ListNotations.
Open Scope Z_scope.

Section SailBoardDispatcher.
  Context (ram_size : Z).
  Local Notation board := (sail_rva20s64_board_config ram_size).
  Local Notation hart0 := 0%nat.
  Local Notation cfg := (board_to_platform_cfg board hart0).
  Local Notation master := (MasterHart hart0).

  Definition runner_sail_store_profile (h : HartState) va w bytes : Prop :=
    let cs := hart_csr h in
    let priv := hart_priv h in
    if cfg_sail_scalar_access cfg && negb (is_aligned va w) then
      runner_scalar_write_ranges_compatible board cfg master cs priv
        (scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccStore)) va w) bytes
    else runner_store_chunks_profile board cfg master cs priv [] (split_access_chunks va w).

  (** After a successful fetch, only writes and atomics constrain the data route.
      The read-route theorem already covers successful reads and bus faults. *)
  Definition runner_sail_instruction_profile h tlb fetch_exec (decoded : option Instr) : Prop :=
    match decoded with
    | Some (I_Store w rs1 rs2 imm) =>
        runner_sail_store_profile h (bv_add (read_xreg h rs1) imm) w
          (word_to_le_bytes w (read_xreg h rs2))
    | Some (I_FStore fw rs1 frs2 imm) =>
        fp_enabled (hart_csr h) = true ->
        let w := match fw with Fp32 => W4 | Fp64 => W8 end in
        runner_sail_store_profile h (bv_add (read_xreg h rs1) imm) w
          (word_to_le_bytes w (read_freg h frs2))
    | Some (I_LR aw aq rl rd rs1) =>
        runner_atomic_route_profile board cfg master h (RunnerLR aw aq rl rd rs1) tlb fetch_exec
    | Some (I_SC aw aq rl rd rs1 rs2) =>
        runner_atomic_route_profile board cfg master h (RunnerSC aw aq rl rd rs1 rs2) tlb fetch_exec
    | Some (I_AMO aw op aq rl rd rs1 rs2) =>
        runner_atomic_route_profile board cfg master h (RunnerAMO aw op aq rl rd rs1 rs2) tlb fetch_exec
    | _ => True
    end.

  Definition runner_sail_fetch_covered exec h : Prop :=
    let '(fetched, fetch_exec) := exec_fetch_instr board cfg master h exec in
    match fetched with
    | FetchFault _ _ _ => True
    | FetchOk _ _ decoded tlb _ =>
        hart_icache h = ∅ /\ runner_sail_instruction_profile h tlb fetch_exec decoded
    end.

  (** Inspect the same path the single-hart runner takes. If a buffer entry
      drains, the RAM write takes precedence over waiting and dispatch. *)
  Definition runner_sail_round_covered (exec : ExecSysState) (sys : SysState) : Prop :=
    match sys_harts sys !! hart0 with
    | None => True
    | Some h =>
        match hart_sbuf h with
        | entry :: _ => range_contains 0x80000000 ram_size (sb_addr entry) W1 = true
        | [] =>
            if hart_wait h then True else
              match select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys hart0)
                (clint_mtime (sys_clint sys)) with
              | Some _ => True
              | None => runner_sail_fetch_covered exec h
              end
        end
    end.

  Local Lemma runner_sail_board_store_access_sound h tlb va w bytes fetch_exec fetch_sys out data_exec :
    0x80000000 + ram_size <= bv_modulus 64 ->
    runner_sail_store_profile h va w bytes ->
    runner_state_agrees fetch_exec fetch_sys ->
    exec_store_scalar board cfg master (hart_csr h) (hart_priv h) [] tlb va w bytes fetch_exec =
      (out, data_exec) ->
    exists txns sys',
      store_scalar_using (runner_translation_policy board) cfg (hart_csr h) (hart_priv h)
        [] tlb va w bytes txns out /\
      bus_txns_step (bus_route_step board master) txns fetch_sys sys' /\
      runner_state_agrees data_exec sys'.
  Proof.
    intros Hrange Hprofile Hrelated Hrun.
    pose proof (runner_sail_board_ptw_reads_match ram_size master Hrange) as Hptw.
    unfold runner_sail_store_profile in Hprofile. cbn beta zeta in Hprofile.
    destruct (cfg_sail_scalar_access cfg && negb (is_aligned va w)) eqn:Hswitch.
    - eapply exec_store_scalar_ranges_sound;
        [exact Hswitch | exact Hrange | exact Hptw | constructor | exact Hprofile
         | exact Hrelated | exact Hrun].
    - eapply exec_store_scalar_legacy_sound;
        [exact Hswitch | exact Hptw | exact Hprofile | exact Hrelated | exact Hrun].
  Qed.

  Local Lemma exec_sail_board_round_load exec sys h len raw w signed rd rs imm tlb ic fetch_exec :
    0x80000000 + ram_size <= bv_modulus 64 ->
    runner_state_agrees exec sys ->
    runner_active_hart0 board sys h ->
    hart_icache h = ∅ ->
    exec_fetch_instr board cfg master h exec =
      (FetchOk len raw (Some (I_Load w signed rd rs imm)) tlb ic, fetch_exec) ->
    runner_sail_board_round_agrees ram_size exec sys.
  Proof.
    intros Hrange Hrelated [Hhart Hbuf Hwait Hnone] Hcache Hfetch.
    pose proof (runner_sail_board_ptw_reads_match ram_size master Hrange) as Hptw.
    pose proof (runner_sail_board_fetch_reads_match ram_size master Hrange) as Hfetches.
    pose proof (runner_sail_board_data_reads_match ram_size master Hrange) as Hreads.
    apply exec_sail_board_round_lift.
    set (va := bv_add (read_xreg h rs) imm).
    destruct (exec_load_scalar board cfg master (hart_csr h) (hart_priv h) [] tlb va w fetch_exec)
      as [[out sbuf'] data_exec] eqn:Hload.
    eapply exec_hart_step_load_sound_from_access; try eassumption.
    intros fetch_sys Hmid.
    destruct (cfg_sail_scalar_access cfg && negb (is_aligned va w)) eqn:Hswitch.
    - eapply exec_load_scalar_ranges_sound;
        [exact Hswitch | exact Hptw | exact Hreads | apply runner_empty_scalar_read_buffer_compatible
         | exact Hmid | exact Hload].
    - eapply exec_load_scalar_legacy_sound;
        [exact Hswitch | exact Hptw | exact Hreads | apply runner_empty_load_buffer_compatible
         | exact Hmid | exact Hload].
  Qed.

  Local Lemma exec_sail_board_round_store exec sys h len raw w rs1 rs2 imm tlb ic fetch_exec :
    let va := bv_add (read_xreg h rs1) imm in
    let bytes := word_to_le_bytes w (read_xreg h rs2) in
    0x80000000 + ram_size <= bv_modulus 64 ->
    runner_state_agrees exec sys ->
    runner_active_hart0 board sys h ->
    hart_icache h = ∅ ->
    runner_sail_store_profile h va w bytes ->
    exec_fetch_instr board cfg master h exec =
      (FetchOk len raw (Some (I_Store w rs1 rs2 imm)) tlb ic, fetch_exec) ->
    runner_sail_board_round_agrees ram_size exec sys.
  Proof.
    intros va bytes Hrange Hrelated [Hhart Hbuf Hwait Hnone] Hcache Hprofile Hfetch.
    pose proof (runner_sail_board_ptw_reads_match ram_size master Hrange) as Hptw.
    pose proof (runner_sail_board_fetch_reads_match ram_size master Hrange) as Hfetches.
    apply exec_sail_board_round_lift.
    destruct (exec_store_scalar board cfg master (hart_csr h) (hart_priv h) [] tlb va w bytes fetch_exec)
      as [out data_exec] eqn:Hstore.
    eapply exec_hart_step_store_sound_from_access; try eassumption.
    intros fetch_sys Hmid. eapply runner_sail_board_store_access_sound; eassumption.
  Qed.

  Local Lemma exec_sail_board_round_atomic exec sys h len raw atomic tlb ic fetch_exec :
    0x80000000 + ram_size <= bv_modulus 64 ->
    runner_state_agrees exec sys ->
    runner_active_hart0 board sys h ->
    hart_icache h = ∅ ->
    runner_atomic_route_profile board cfg master h atomic tlb fetch_exec ->
    exec_fetch_instr board cfg master h exec =
      (FetchOk len raw (Some (runner_atomic_decoded atomic)) tlb ic, fetch_exec) ->
    runner_sail_board_round_agrees ram_size exec sys.
  Proof.
    intros Hrange Hrelated [Hhart Hbuf Hwait Hnone] Hcache Hprofile Hfetch.
    apply exec_sail_board_round_lift.
    eapply exec_hart_step_atomic_sound; try eassumption.
    - now apply runner_sail_board_ptw_reads_match.
    - now apply runner_sail_board_fetch_reads_match.
  Qed.

  Theorem exec_sail_board_active_round_covered exec sys h :
    0x80000000 + ram_size <= bv_modulus 64 ->
    runner_state_agrees exec sys ->
    runner_active_hart0 board sys h ->
    runner_sail_fetch_covered exec h ->
    runner_sail_board_round_agrees ram_size exec sys.
  Proof.
    intros Hrange Hrelated Hactive Hcovered. unfold runner_sail_fetch_covered in Hcovered.
    destruct (exec_fetch_instr board cfg master h exec) as [fetched fetch_exec] eqn:Hfetch.
    destruct fetched as [len raw decoded tlb ic|exc va tlb].
    2: { eapply exec_sail_board_round_fetch_fault; eassumption. }
    destruct Hcovered as [Hcache Hinstruction].
    destruct decoded as [instruction|].
    2: { eapply exec_sail_board_round_integer; first [eassumption | exact I]. }
    destruct instruction; cbn [runner_sail_instruction_profile] in Hinstruction.
    all: try solve [
      eapply exec_sail_board_round_integer; try eassumption; exact I
    | eapply exec_sail_board_round_fence_wfi; try eassumption; exact I
    | eapply exec_sail_board_round_sync_trap; try eassumption; exact I
    | eapply exec_sail_board_round_fp_compute; try eassumption;
        unfold runner_fp_computation; cbn [fp_dst_freg fp_dst_xreg];
        solve [left; discriminate | right; discriminate]
    | eapply exec_sail_board_round_load; eassumption
    | eapply exec_sail_board_round_store; eassumption
    | eapply exec_sail_board_round_fload; eassumption
    | eapply exec_sail_board_round_fstore; eassumption ].
    all: lazymatch type of Hfetch with
    | context [I_LR ?aw ?aq ?rl ?rd ?rs1] =>
        eapply (exec_sail_board_round_atomic exec sys h len raw (RunnerLR aw aq rl rd rs1)); eassumption
    | context [I_SC ?aw ?aq ?rl ?rd ?rs1 ?rs2] =>
        eapply (exec_sail_board_round_atomic exec sys h len raw (RunnerSC aw aq rl rd rs1 rs2)); eassumption
    | context [I_AMO ?aw ?op ?aq ?rl ?rd ?rs1 ?rs2] =>
        eapply (exec_sail_board_round_atomic exec sys h len raw (RunnerAMO aw op aq rl rd rs1 rs2)); eassumption
    | context [I_CSRReg ?op ?rd ?rs1 ?addr] =>
        eapply (exec_sail_board_round_csr ram_size exec sys h len raw op rd addr (RunnerCsrReg rs1)); eassumption
    | context [I_CSRImm ?op ?rd ?uimm ?addr] =>
        eapply (exec_sail_board_round_csr ram_size exec sys h len raw op rd addr (RunnerCsrImm uimm)); eassumption
    end.
  Qed.

  Theorem exec_sail_board_round_dispatch_sound exec sys :
    0x80000000 + ram_size <= bv_modulus 64 ->
    runner_state_agrees exec sys ->
    runner_sail_round_covered exec sys ->
    runner_sail_board_round_agrees ram_size exec sys.
  Proof.
    intros Hrange Hrelated Hcovered. unfold runner_sail_round_covered in Hcovered.
    destruct (sys_harts sys !! hart0) as [h|] eqn:Hhart.
    2: { apply exec_sail_board_round_lift. exists sys. split; [constructor|].
         rewrite (exec_hart_step_absent board hart0 exec sys Hrelated Hhart). exact Hrelated. }
    destruct (hart_sbuf h) as [|entry rest] eqn:Hbuffer.
    2: { pose proof (runner_sail_board_drain_ram_target ram_size entry Hrange Hcovered) as Htarget.
         destruct (exec_hart_step_ram_drain_sound board hart0 exec sys h entry rest
           Hrange Htarget Hrelated Hhart Hbuffer) as (bus_sys & next & Hbus & Hnext & Hstep & Hlookup & Hafter).
         apply exec_sail_board_round_lift. exists next. split; [econstructor; [exact Hstep|constructor]|exact Hafter]. }
    destruct (hart_wait h) eqn:Hwait.
    { destruct (exec_hart_step_waiting_sound board hart0 exec sys h Hrelated Hhart Hbuffer Hwait)
        as [next [Hstep Hafter]].
      apply exec_sail_board_round_lift. exists next. split; [econstructor; [exact Hstep|constructor]|exact Hafter]. }
    destruct (select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys hart0)
      (clint_mtime (sys_clint sys))) as [irq|] eqn:Hirq.
    { destruct (exec_hart_step_interrupt_sound board hart0 exec sys h irq Hrelated Hhart Hbuffer Hwait Hirq)
        as [next [Hstep Hafter]].
      apply exec_sail_board_round_lift. exists next. split; [econstructor; [exact Hstep|constructor]|exact Hafter]. }
    eapply exec_sail_board_active_round_covered; [exact Hrange | exact Hrelated | constructor; eassumption | exact Hcovered].
  Qed.
End SailBoardDispatcher.
