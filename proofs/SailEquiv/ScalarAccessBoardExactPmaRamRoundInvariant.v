(** * Recover the exact reachable invariant after a served RAM round *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge RamChunks
  SeqMacroOutcome ICacheBoundary ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardClockSchedule ScalarAccessWriteRangeServedPageFault.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reachable_ram_round_invariant `{FloatOps}
    initial_ram disk sectors sys h s step_no sys' h' s' ram'
    fetch_txns data_txns len raw decoded tlb ic outcome :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let ram := sys_ram sys in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  fetch_instr_direct cfg h fetch_txns (FetchOk len raw decoded tlb ic) ->
  bus_txns_step bus fetch_txns ram ram ->
  hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) bus h ram
    (mkHartMacroObservation outcome (fetch_txns ++ data_txns)) h' ram' ->
  hart_icache h' = ic ->
  sys_ram sys' = ram' ->
  (bus_txns_step bus data_txns ram ram' ->
    icache_byte_matches_ram ram ic -> icache_byte_matches_ram ram' ic) ->
  scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' ->
  R_scalar_exact_board_boundary 0x80000000 sys' h' s' ->
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' s'.
Proof.
  intros board cfg bus ram (Hreach & Hcoherent & _) Hfetch Hfetch_bus Hsource
    Hcache Hram Hpreserve Hclocked Hboundary.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram
    fetch_txns len raw decoded tlb ic ram Hsize Hcoherent Hfetch Hfetch_bus))
    as Hcoherent_fetch.
  assert (Hwhole : bus_txns_step bus (fetch_txns ++ data_txns) ram ram').
  { inversion Hsource; subst. eapply bus_txns_step_append; eassumption. }
  pose proof (ram_bus_txns_step_split (vb_ram_base board) (vb_ram_size board)
    fetch_txns data_txns ram ram ram' Hfetch_bus Hwhole) as Hdata_bus.
  split.
  - eapply rt_trans; [exact Hreach|].
    destruct Hclocked as [[Hschedule _ _] _].
    exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
  - split; [|exact Hboundary].
    rewrite Hram, Hcache.
    exact (Hpreserve Hdata_bus Hcoherent_fetch).
Qed.
