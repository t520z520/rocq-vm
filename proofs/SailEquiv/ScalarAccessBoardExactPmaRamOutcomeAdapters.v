(** * Package observed ordinary data rounds for outcome-preserving replay *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule SeqMacroOutcome BoundaryOutcomeAgreement
  ICacheBoundary ScalarAccessPointerMask ScalarAccessBoardControls
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaObservedRamRound
  ScalarAccessBoardExactPmaReachableStoreReflect
  ScalarAccessBoardExactPmaRamRoundInvariant ScalarAccessBoardExactPmaRamOutcomeSchedule.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_covered_retirement_outcome_round `{FloatOps}
    (policy : scalar_exact_board_ram_store_cache_policy)
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_ram_store_cache_policy_sound policy ->
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_pmm_disabled s PrivM ->
  scalar_exact_board_observed_ram_round_covered_with_cache_policy policy i sys h s waiting trace ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' txns,
    final_mem = board_memory sys' /\
    scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s
      waiting sys' h' final trace (mkHartMacroObservation HRetired txns).
Proof.
  intros Hsound Hinvariant Hpmm Hcover Hrun.
  pose proof Hcover as (Hexit & _ & Hobserved & _).
  destruct (scalar_exact_board_match_observed_ram_round_with_cache_policy policy initial_ram disk sectors
    i sys h s waiting final final_mem trace Hsound Hinvariant Hpmm Hcover Hrun)
    as (_ & _ & sys' & h' & txns & Hsource & Hclock & Hnext & _ & Hmemory & Hcontrols).
  exists sys', h', txns. split; [exact Hmemory|].
  constructor; try assumption.
  rewrite Hexit. exact Hobserved.
Qed.

Theorem scalar_exact_board_served_trap_outcome_round `{FloatOps}
    initial_ram disk sectors i sys h s waiting sys' h' final trace ram'
    fetch_txns data_txns len raw decoded tlb ic cause address :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  fetch_instr_direct cfg h fetch_txns (FetchOk len raw decoded tlb ic) ->
  bus_txns_step bus fetch_txns (sys_ram sys) (sys_ram sys) ->
  hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
    (mkHartMacroObservation (HTrap false cause address) (fetch_txns ++ data_txns)) h' ram' ->
  hart_icache h' = ic ->
  sys_ram sys' = ram' ->
  (bus_txns_step bus data_txns (sys_ram sys) ram' ->
    icache_byte_matches_ram (sys_ram sys) ic -> icache_byte_matches_ram ram' ic) ->
  sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
    s (board_memory sys) waiting trace (HTrap false cause address) ->
  scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' h' final ->
  R_scalar_exact_board_boundary 0x80000000 sys' h' final ->
  scalar_board_controls_preserved s final ->
  scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s
    waiting sys' h' final trace (mkHartMacroObservation (HTrap false cause address)
      (fetch_txns ++ data_txns)).
Proof.
  intros Hinvariant Hfetch Hfetch_bus Hsource Hcache Hram Hpreserve Hobserve Hclock Hboundary Hcontrols.
  pose proof (scalar_exact_board_reachable_ram_round_invariant initial_ram disk sectors
    sys h s (input_step_no i) sys' h' final ram' fetch_txns data_txns len raw decoded tlb ic
    (HTrap false cause address) Hinvariant Hfetch Hfetch_bus Hsource Hcache Hram
    Hpreserve Hclock Hboundary) as Hnext.
  constructor; try assumption.
  now rewrite Hram.
Qed.
