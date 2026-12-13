(** Match actual STORE rounds from the generated fetch and the source event. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions gmap.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailMacro SailMacroOutcome SeqMacroOutcome SailPhysicalBus
  SailScalarPhysicalBus SailBoardInputs SailRun ClockBridge MacroSchedule
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaGeneratedStoreCacheRepairable
  ScalarAccessBoardExactPmaReachableStoreBeforeCacheRepair
  ScalarAccessBoardExactPmaCacheRepairableSchedule
  ScalarAccessBoardSourceFetchTotal
  ScalarAccessExactBoardCacheRepairableReplaceSource
  ScalarAccessExactBoardStoreRoutedApertureRound
  ScalarAccessRawLoadStoreDecodeInversion
  ScalarAccessSourceRoutedStoreSourceRelabel
  ScalarAccessBoardExactPmaCacheRepairableRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardStoreRoutedApertureClassify.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaActualBaseFetchMatchLean.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaReachableDataProfile.
From RocqVMProofs.SailEquiv Require Import BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPointerMask.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import MemComposition.
From RocqVMProofs.SailEquiv Require Import StoreBuffer ICacheBoundary.

From RocqVMProofs.SailEquiv Require Import RamChunks.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceFetchObservationDeterminism.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceServedTranslationWitness.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaSplitStoreExecuteReflect.

From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardStoreRepairRouteWitness.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardGeneratedStoreApertureReplaceSource.

From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardGeneratedStoreServedRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardRetiredBusLowBound.

Import ListNotations.
Open Scope Z_scope.

Section StoreServedLowBound.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition route := bus_route_step board (MasterHart 0%nat).
Local Definition ram_bus := ram_bus_step 0x80000000 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Local Definition req_addr := ScalarAccessExactBoardRetiredBusLowBound.req_addr.

Theorem scalar_exact_board_generated_store_served_round_from_raw_low_bound
    i sys sys' h s waiting final final_mem trace
    w (raw : bv 32) (delta : bv 64) rs1 rs2 fetched t_fetch
    (event_txns : list BusTxn)
    (source_boundary : HartState) :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  decode32 raw = Some (I_Store w rs1 rs2 delta) ->
  scalar_pmm_disabled s PrivM ->
  input_exit_wait i = false /\ macro_ticks_once i /\
    sail_macro_observes_hart_outcome handle (input_step_no i) false s
      (memory sys) waiting trace HRetired ->
  sail_run handle (Sail.fetch tt)
    (sample_retirement_state (sail_mip_before_callback s), memory sys)
    (ST.F_Base raw) (fetched, memory sys) t_fetch ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i)
    (input_tick i) s (memory sys) waiting final final_mem trace ->
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) ->
  hart_sbuf h = [] ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) h (HRetired, HBus event_txns) source_boundary ->
  bus_txns_step route event_txns sys sys' ->
  Forall (fun txn => 0x80000000 <= bv_unsigned (req_addr (fst txn)))
    event_txns ->
  exists sys1 h1 direct_observation,
    final_mem = memory sys1 /\ waiting = false /\
    direct_observation = mkHartMacroObservation HRetired
      (event_txns ++ map drain_txn (hart_sbuf source_boundary)) /\
    set_sbuf source_boundary [] = h1 /\
    scalar_exact_board_cache_repairable_round initial_ram disk sectors
      i sys h s waiting sys1 h1 final trace direct_observation.
Proof.
  intros Hinv Hdecode Hpmm Hadmit Hfetch Hrun Hcoherent Hempty Hstep Hroute Hlow.
  pose proof (scalar_exact_board_retired_bus_low_bound_is_ram
    _ _ _ _ _ _ _ _ Hstep Hroute Hlow) as Haperture.
  eapply scalar_exact_board_generated_store_served_round_from_raw; eassumption.
Qed.

End StoreServedLowBound.
