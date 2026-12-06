(** * Sail board rounds for runner scalar range loads and stores *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import base gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import RunnerSystemSchedule RunnerSailCoveredRounds
  RunnerScalarReadRangesSound RunnerScalarWriteRangesSound.

Import ListNotations.
Open Scope Z_scope.

Theorem exec_sail_board_round_misaligned_load ram_size exec sys h len raw w signed rd rs imm
    fetched_tlb fetched_ic fetch_exec out sbuf' data_exec :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0%nat in
  let master := MasterHart 0%nat in
  let va := bv_add (read_xreg h rs) imm in
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_state_agrees exec sys ->
  runner_active_hart0 board sys h ->
  hart_icache h = ∅ ->
  (cfg_sail_scalar_access cfg && negb (is_aligned va w)) = true ->
  exec_fetch_instr board cfg master h exec =
    (FetchOk len raw (Some (I_Load w signed rd rs imm)) fetched_tlb fetched_ic, fetch_exec) ->
  exec_load_scalar board cfg master (hart_csr h) (hart_priv h) [] fetched_tlb va w fetch_exec =
    (out, sbuf', data_exec) ->
  runner_sail_board_round_agrees ram_size exec sys.
Proof.
  intros board cfg master va Hrange Hrelated [Hhart Hbuf Hwait Hnone] Hcache Hswitch Hfetch Hload.
  apply exec_sail_board_round_lift.
  eapply exec_sail_board_hart_step_misaligned_load_sound; eassumption.
Qed.

Theorem exec_sail_board_round_misaligned_store ram_size exec sys h len raw w rs1 rs2 imm
    fetched_tlb fetched_ic fetch_exec out data_exec :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0%nat in
  let master := MasterHart 0%nat in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let va := bv_add (read_xreg h rs1) imm in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let ranges := scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccStore)) va w in
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_state_agrees exec sys ->
  runner_active_hart0 board sys h ->
  hart_icache h = ∅ ->
  (cfg_sail_scalar_access cfg && negb (is_aligned va w)) = true ->
  runner_scalar_write_ranges_compatible board cfg master cs priv ranges bytes ->
  exec_fetch_instr board cfg master h exec =
    (FetchOk len raw (Some (I_Store w rs1 rs2 imm)) fetched_tlb fetched_ic, fetch_exec) ->
  exec_store_scalar board cfg master cs priv [] fetched_tlb va w bytes fetch_exec =
    (out, data_exec) ->
  runner_sail_board_round_agrees ram_size exec sys.
Proof.
  intros board cfg master cs priv va bytes ranges Hrange Hrelated [Hhart Hbuf Hwait Hnone]
    Hcache Hswitch Hcompat Hfetch Hstore.
  apply exec_sail_board_round_lift.
  eapply exec_sail_board_hart_step_misaligned_store_sound; eassumption.
Qed.
