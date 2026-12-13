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

Import ListNotations.
Open Scope Z_scope.

From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardGeneratedStoreWitnessRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardStoreRepairWitnessFromSource.

Section GeneratedStoreServedRound.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition route := bus_route_step board (MasterHart 0%nat).
Local Definition ram_bus := ram_bus_step 0x80000000 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_generated_store_served_round
    i sys sys' h s waiting final final_mem trace
    w (imm : bv 12) rs1 rs2 fetched t_fetch
    (event_txns : list BusTxn)
    (source_boundary : HartState) :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_pmm_disabled s PrivM ->
  input_exit_wait i = false /\ macro_ticks_once i /\
    sail_macro_observes_hart_outcome handle (input_step_no i) false s
      (memory sys) waiting trace HRetired ->
  sail_run handle (Sail.fetch tt)
    (sample_retirement_state (sail_mip_before_callback s), memory sys)
    (ST.F_Base (encode_store w imm rs1 rs2)) (fetched, memory sys) t_fetch ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i)
    (input_tick i) s (memory sys) waiting final final_mem trace ->
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) ->
  hart_sbuf h = [] ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) h (HRetired, HBus event_txns) source_boundary ->
  bus_txns_step route event_txns sys sys' ->
  Forall (fun txn => req_in_range 0x80000000 0x80000000 (fst txn) = true)
    event_txns ->
  exists sys1 h1 direct_observation,
    final_mem = memory sys1 /\ waiting = false /\
    direct_observation = mkHartMacroObservation HRetired
      (event_txns ++ map drain_txn (hart_sbuf source_boundary)) /\
    set_sbuf source_boundary [] = h1 /\
    scalar_exact_board_cache_repairable_round initial_ram disk sectors
      i sys h s waiting sys1 h1 final trace direct_observation.
Proof.
  intros Hinv Hpmm Hadmit Hfetch_generated Hrun Hcoherent Hempty Hstep
    Hroute Hrequests.
  pose proof Hinv as (Hreach & Hboundary & Hscalarboundary).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors
      sys h s Hreach Hscalarboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Haligned & _ & _ & _ & _ & Hpmm_profile).
  destruct (scalar_exact_board_actual_base_fetch_match_lean sys h s
      (encode_store w imm rs1 rs2) fetched t_fetch
      Hscalarboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hfetch_generated)
    as (canonical_fetch & actual_tlb & actual_ic & Hmatch
      & Hfetch_success & Hactual_cache).
  destruct Hmatch as (Hcanonical_fetch & Hcanonical_fetch_bus & _).
  assert (Hdecode_store : decode32 (encode_store w imm rs1 rs2) =
      Some (I_Store w rs1 rs2 (sext64 imm))).
  { apply vm_decode_store. }
  pose proof Hcanonical_fetch as Hfetch.
  rewrite Hdecode_store in Hcanonical_fetch.
  assert (Hsource_range : forall pa,
      pma_check_access cfg pa W2 AccFetch false false <> None ->
      range_contains 0x80000000 0x80000000 pa W2 = true).
  { intros pa Hallow.
    exact (proj1 (scalar_sail_board_fetch_pma_allows_iff_range
      0x80000000 0 pa W2 ltac:(lia)) Hallow). }
  destruct (scalar_exact_board_store_routed_aperture_classified
      cfg (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) h sys
      sys' canonical_fetch event_txns (encode_store w imm rs1 rs2)
      w rs1 rs2 (sext64 imm) actual_tlb actual_ic source_boundary
      Hsource_range Hcoherent Hcanonical_fetch Hcanonical_fetch_bus Hstep
      Hrequests Hroute)
    as (source_fetch & source_data & source_ic & source_sbuf & source_data_tlb
      & Hsource_fetch & Hsource_store & Hevent_split & Hsource_fetch_bus
      & Hsource_data_bus & Hsource_boundary).
  assert (Hdata_requests : Forall
      (fun txn => req_in_range 0x80000000 0x80000000 (fst txn) = true) source_data).
  { rewrite Hevent_split in Hrequests. apply Forall_app in Hrequests as [_ Hdata]. exact Hdata. }
  pose proof (scalar_exact_board_store_repair_witness_from_served_store
    sys h w imm rs1 rs2 actual_tlb source_sbuf source_data_tlb source_data
    (sys_ram sys') Hempty Hdata_requests Hsource_store Hsource_data_bus) as Hwitness.
  exact (scalar_exact_board_generated_store_witness_round initial_ram disk sectors
    i sys sys' h s waiting final final_mem trace w imm rs1 rs2 fetched t_fetch
    actual_tlb canonical_fetch actual_ic event_txns source_boundary
    Hinv Hpmm Hadmit Hfetch_generated Hfetch Hcanonical_fetch_bus Hwitness
    Hrun Hcoherent Hempty Hstep Hroute Hrequests).
Qed.

Theorem scalar_exact_board_generated_store_served_round_from_raw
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
  Forall (fun txn => req_in_range 0x80000000 0x80000000 (fst txn) = true)
    event_txns ->
  exists sys1 h1 direct_observation,
    final_mem = memory sys1 /\ waiting = false /\
    direct_observation = mkHartMacroObservation HRetired
      (event_txns ++ map drain_txn (hart_sbuf source_boundary)) /\
    set_sbuf source_boundary [] = h1 /\
    scalar_exact_board_cache_repairable_round initial_ram disk sectors
      i sys h s waiting sys1 h1 final trace direct_observation.
Proof.
  intros Hinv Hdecode Hpmm Hadmit Hfetch Hrun Hcoherent Hempty Hstep Hroute Haperture.
  destruct (scalar_decode32_store_raw_encoding raw w rs1 rs2 delta Hdecode)
    as (Hraw & _).
  rewrite Hraw in Hfetch.
  eapply scalar_exact_board_generated_store_served_round; eassumption.
Qed.

End GeneratedStoreServedRound.
