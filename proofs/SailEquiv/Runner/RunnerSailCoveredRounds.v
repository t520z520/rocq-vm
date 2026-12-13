(** * Covered runner hart paths refine actual single-hart Sail board rounds *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import base gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Hart FloatFlocq.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import RunnerSystemSchedule RunnerHartLoadSound
  RunnerHartStoreSound RunnerStoreChunksSound RunnerLoadChunksSound RunnerHartFetchFaultSound
  RunnerIntegerStepSound RunnerHartDrainSound.

Import ListNotations.
Open Scope Z_scope.

Definition runner_exec_clint_tick (exec : ExecSysState) : ExecSysState :=
  BuildExecSysState (esys_harts exec) (esys_rom exec) (esys_ram exec)
    (clint_tick (esys_clint exec)) (esys_plic exec) (esys_uart exec)
    (esys_blk exec) (esys_disk exec) (esys_sig exec).

Definition runner_source_clint_tick (sys : SysState) : SysState :=
  BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
    (clint_tick (sys_clint sys)) (sys_plic sys) (sys_uart sys)
    (sys_blk sys) (sys_sig sys).

Theorem exec_sail_board_round_from_hart0 ram_size exec sys after_hart :
  let board := sail_rva20s64_board_config ram_size in
  sys_silent_steps board sys after_hart ->
  runner_state_agrees (exec_hart_step board 0%nat exec) after_hart ->
  exec_sys_step board exec = (None, runner_exec_clint_tick (exec_hart_step board 0%nat exec)) /\
  sys_silent_steps board sys (runner_source_clint_tick after_hart) /\
  runner_state_agrees (runner_exec_clint_tick (exec_hart_step board 0%nat exec))
    (runner_source_clint_tick after_hart).
Proof.
  intros board Hsteps Hrelated. split; [reflexivity|]. split.
  - eapply RunnerSystemSchedule.sys_silent_steps_trans; [exact Hsteps |].
    econstructor; [apply Sys_ClintTick | constructor].
  - destruct Hrelated. constructor; simpl in *; congruence.
Qed.

Definition runner_sail_board_round_agrees ram_size exec sys : Prop :=
  let board := sail_rva20s64_board_config ram_size in
  exists next_exec next_sys,
    exec_sys_step board exec = (None, next_exec) /\
    sys_silent_steps board sys next_sys /\
    runner_state_agrees next_exec next_sys.

Lemma exec_sail_board_round_lift ram_size exec sys :
  let board := sail_rva20s64_board_config ram_size in
  (exists after_hart, sys_silent_steps board sys after_hart /\
    runner_state_agrees (exec_hart_step board 0%nat exec) after_hart) ->
  runner_sail_board_round_agrees ram_size exec sys.
Proof.
  intros board (after_hart & Hsteps & Hrelated).
  exists (runner_exec_clint_tick (exec_hart_step board 0%nat exec)), (runner_source_clint_tick after_hart).
  now apply exec_sail_board_round_from_hart0.
Qed.

Record runner_active_hart0 (board : VirtBoardConfig) (sys : SysState) (h : HartState) : Prop := {
  rah_hart : sys_harts sys !! 0%nat = Some h;
  rah_buffer : hart_sbuf h = [];
  rah_wait : hart_wait h = false;
  rah_irq : select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0%nat)
    (clint_mtime (sys_clint sys)) = None
}.

Theorem exec_sail_board_round_legacy_load ram_size exec sys h len raw w signed rd rs imm
    fetched_tlb fetched_ic fetch_exec out sbuf' data_exec :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0%nat in
  let master := MasterHart 0%nat in
  let va := bv_add (read_xreg h rs) imm in
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_state_agrees exec sys ->
  runner_active_hart0 board sys h ->
  hart_icache h = ∅ ->
  (cfg_sail_scalar_access cfg && negb (is_aligned va w)) = false ->
  exec_fetch_instr board cfg master h exec =
    (FetchOk len raw (Some (I_Load w signed rd rs imm)) fetched_tlb fetched_ic, fetch_exec) ->
  exec_load_scalar board cfg master (hart_csr h) (hart_priv h) [] fetched_tlb va w fetch_exec =
    (out, sbuf', data_exec) ->
  runner_sail_board_round_agrees ram_size exec sys.
Proof.
  intros board cfg master va Hrange Hrelated [Hhart Hbuf Hwait Hnone] Hcache Hlegacy Hfetch Hload.
  apply exec_sail_board_round_lift.
  eapply exec_sail_board_hart_step_legacy_load_sound; eassumption.
Qed.

Theorem exec_sail_board_round_legacy_ram_store ram_size exec sys h len raw w rs1 rs2 imm
    fetched_tlb fetched_ic fetch_exec out data_exec :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0%nat in
  let master := MasterHart 0%nat in
  let va := bv_add (read_xreg h rs1) imm in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_state_agrees exec sys ->
  runner_active_hart0 board sys h ->
  hart_icache h = ∅ ->
  (cfg_sail_scalar_access cfg && negb (is_aligned va w)) = false ->
  Forall (runner_store_chunk_ram_only board cfg master (hart_csr h) (hart_priv h))
    (split_access_chunks va w) ->
  exec_fetch_instr board cfg master h exec =
    (FetchOk len raw (Some (I_Store w rs1 rs2 imm)) fetched_tlb fetched_ic, fetch_exec) ->
  exec_store_scalar board cfg master (hart_csr h) (hart_priv h) [] fetched_tlb va w bytes fetch_exec =
    (out, data_exec) ->
  runner_sail_board_round_agrees ram_size exec sys.
Proof.
  intros board cfg master va bytes Hrange Hrelated [Hhart Hbuf Hwait Hnone]
    Hcache Hlegacy Hram Hfetch Hstore.
  apply exec_sail_board_round_lift.
  eapply exec_sail_board_hart_step_legacy_ram_store_sound; eassumption.
Qed.

Theorem exec_sail_board_round_fetch_fault ram_size exec sys h exc va tlb after_fetch :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0%nat in
  let master := MasterHart 0%nat in
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_state_agrees exec sys ->
  runner_active_hart0 board sys h ->
  exec_fetch_instr board cfg master h exec = (FetchFault exc va tlb, after_fetch) ->
  runner_sail_board_round_agrees ram_size exec sys.
Proof.
  intros board cfg master Hrange Hrelated [Hhart Hbuf Hwait Hnone] Hfetch.
  destruct (exec_hart_step_fetch_fault_sound board 0%nat exec sys h exc va tlb after_fetch
    (runner_sail_board_ptw_reads_match ram_size master Hrange)
    (runner_sail_board_fetch_reads_match ram_size master Hrange)
    Hrelated Hhart Hbuf Hwait Hnone Hfetch) as (next & Hstep & Hafter).
  apply exec_sail_board_round_lift. exists next. split; [|exact Hafter].
  econstructor; [exact Hstep | constructor].
Qed.

Theorem exec_sail_board_round_integer ram_size exec sys h len raw decoded tlb ic after_fetch :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0%nat in
  let master := MasterHart 0%nat in
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_state_agrees exec sys ->
  runner_active_hart0 board sys h ->
  hart_icache h = ∅ ->
  exec_fetch_instr board cfg master h exec = (FetchOk len raw decoded tlb ic, after_fetch) ->
  runner_integer_decode decoded ->
  runner_sail_board_round_agrees ram_size exec sys.
Proof.
  intros board cfg master Hrange Hrelated [Hhart Hbuf Hwait Hnone] Hcache Hfetch Hdecode.
  apply exec_sail_board_round_lift.
  eapply exec_hart_step_integer_sound; try eassumption.
  - now apply runner_sail_board_ptw_reads_match.
  - now apply runner_sail_board_fetch_reads_match.
Qed.

Theorem exec_sail_board_rounds_drain_ram ram_size entries exec sys h :
  let board := sail_rva20s64_board_config ram_size in
  0x80000000 + ram_size <= bv_modulus 64 ->
  Forall (fun entry => range_contains 0x80000000 ram_size (sb_addr entry) W1 = true) entries ->
  runner_state_agrees exec sys ->
  sys_harts sys !! 0%nat = Some h ->
  hart_sbuf h = entries ->
  exists next,
    sys_silent_steps board sys next /\
    sys_harts next !! 0%nat = Some (set_sbuf h []) /\
    runner_state_agrees (fold_left (fun e _ => snd (exec_sys_step board e)) entries exec) next.
Proof.
  intros board Hnowrap Hentries. revert exec sys h.
  induction Hentries as [|head tail Hrange Htail IH]; intros exec sys h Hrelated Hhart Hbuffer.
  - exists sys. split; [constructor|]. split; [|exact Hrelated].
    replace (set_sbuf h []) with h by (destruct h; simpl in Hbuffer; now subst).
    exact Hhart.
  - pose proof (runner_sail_board_drain_ram_target ram_size head Hnowrap Hrange) as Htarget.
    destruct (exec_hart_step_ram_drain_sound board 0%nat exec sys h head tail
      Hnowrap Htarget Hrelated Hhart Hbuffer)
      as (bus_sys & drained & Hbus & Hdrained & Hstep & Hlookup & Hdrain_related).
    assert (Hone : sys_silent_steps board sys drained) by
      (econstructor; [exact Hstep | constructor]).
    destruct (exec_sail_board_round_from_hart0 ram_size exec sys drained Hone Hdrain_related)
      as (Hround & Hsteps & Hround_related).
    destruct (IH (runner_exec_clint_tick (exec_hart_step board 0%nat exec))
      (runner_source_clint_tick drained) (set_sbuf h tail)
      Hround_related Hlookup eq_refl) as (next & Hrest & Hnext & Hfinal).
    exists next. split.
    + eapply RunnerSystemSchedule.sys_silent_steps_trans; eassumption.
    + cbn [fold_left]. fold board in Hround. rewrite Hround. split; [exact Hnext | exact Hfinal].
Qed.
