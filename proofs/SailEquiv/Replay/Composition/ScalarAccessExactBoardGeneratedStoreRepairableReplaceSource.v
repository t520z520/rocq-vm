(** Generated actual STORE runs can be reflected before cache repair.  The
    generated Sail run remains the authoritative state/memory endpoint. *)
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
From RocqVMProofs.SailEquiv Require Import BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPointerMask.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import MemComposition.
From RocqVMProofs.SailEquiv Require Import StoreBuffer ICacheBoundary.

Import ListNotations.
Open Scope Z_scope.

Section GeneratedStoreReplace.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition route := bus_route_step board (MasterHart 0%nat).
Local Definition ram_bus := ram_bus_step 0x80000000 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_generated_store_repairable_replace_actual_source
    i sys sys' h s waiting final final_mem trace
    w (imm : bv 12) rs1 rs2 fetched t_fetch
    (event_txns canonical_fetch canonical_data : list BusTxn)
    (canonical_tlb : TlbState) (canonical_ic : ICacheState)
    (canonical_sbuf : list StoreBufEntry) (canonical_data_tlb : TlbState)
    (canonical_ram : RamState) (source_boundary : HartState) :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_pmm_disabled s PrivM ->
  input_exit_wait i = false /\ macro_ticks_once i /\
    sail_macro_observes_hart_outcome handle (input_step_no i) false s
      (memory sys) waiting trace HRetired ->
  sail_run handle (Sail.fetch tt)
    (sample_retirement_state (sail_mip_before_callback s), memory sys)
    (ST.F_Base (encode_store w imm rs1 rs2)) (fetched, memory sys) t_fetch ->
  scalar_exact_board_ram_store_repair_route sys h w imm rs1 rs2 ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i)
    (input_tick i) s (memory sys) waiting final final_mem trace ->
  hart_priv h = PrivM ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) PrivM AccFetch) = false ->
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) ->
  hart_sbuf h = [] ->
  fetch_instr_direct cfg h canonical_fetch
    (FetchOk 4 (encode_store w imm rs1 rs2)
      (Some (I_Store w rs1 rs2 (sext64 imm))) canonical_tlb canonical_ic) ->
  bus_txns_step ram_bus canonical_fetch (sys_ram sys) (sys_ram sys) ->
  store_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h)
    (hart_sbuf h) canonical_tlb
    (bv_add (read_xreg h rs1) (sext64 imm)) w
    (word_to_le_bytes w (read_xreg h rs2)) canonical_data
    (StoreOk canonical_sbuf canonical_data_tlb) ->
  bus_txns_step ram_bus canonical_data (sys_ram sys) canonical_ram ->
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
    set_sbuf source_boundary [] = h1 /\ sys_ram sys' = canonical_ram /\
    scalar_exact_board_cache_repairable_round initial_ram disk sectors
      i sys h s waiting sys1 h1 final trace direct_observation.
Proof.
  intros Hinv Hpmm (Hexit & Htick & Hobserved_retired) Hfetch_generated
    Hroute_generated Hrun Hpriv Hbare Hcoherent Hempty
    Hfetch Hfetch_bus Hstore Hstore_bus Hstep Hroute Hrequests.
  destruct (scalar_exact_board_generated_store_cache_repairable_round
      initial_ram disk sectors i sys h s waiting final final_mem trace w imm
      rs1 rs2 fetched t_fetch Hinv Hpmm
      (conj Hexit (conj Htick Hobserved_retired)) Hfetch_generated
      Hroute_generated Hrun)
    as (sys1 & h1 & observation & Hmemory & Hwaiting & Hround).
  rewrite Hexit in Hrun.
  assert (Hsource_range : forall pa,
      pma_check_access cfg pa W2 AccFetch false false <> None ->
      range_contains 0x80000000 0x80000000 pa W2 = true).
  { intros pa Hallow.
    exact (proj1 (scalar_sail_board_fetch_pma_allows_iff_range
      0x80000000 0 pa W2 ltac:(lia)) Hallow). }
  destruct observation as [out typed_txns].
  pose proof Hround as Hround_original.
  destruct Hround as [Htyped_source Htyped_observed Hclocked Hpre Hcontrols].
  assert (Htyped_observed_fixed : sail_macro_observes_hart_outcome handle
      (input_step_no i) false s (memory sys) waiting trace out).
  { rewrite Hexit in Htyped_observed. exact Htyped_observed. }
  pose proof (sail_macro_hart_outcome_unique handle (input_step_no i) false
      (input_tick i) s (memory sys) waiting final final_mem trace out HRetired
      Hrun Htyped_observed_fixed Hobserved_retired) as Hout.
  subst out.
  destruct (scalar_exact_board_store_routed_aperture_canonical_outcome
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) sys sys' h
      event_txns canonical_fetch canonical_data (encode_store w imm rs1 rs2)
      w rs1 rs2 (sext64 imm) canonical_tlb canonical_ic canonical_sbuf
      canonical_data_tlb canonical_ram source_boundary Hpriv Hbare Hcoherent
      Hfetch Hfetch_bus Hstore Hstore_bus Hstep Hroute Hrequests)
    as (source_fetch & source_data & source_ic & Hsource_fetch & Hsource_store
      & Hevent & Hsource_fetch_bus & Hdata_eq & Hsource_data_bus
      & Hsource_boundary & Hram).
  destruct (scalar_source_routed_store_source_relabel
      cfg (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      0x80000000 0x80000000 h (sys_ram sys)
      (encode_store w imm rs1 rs2) w rs1 rs2 (sext64 imm)
      canonical_tlb source_ic canonical_sbuf canonical_data_tlb source_data
      canonical_ram source_fetch typed_txns h1 (sys_ram sys1)
      event_txns source_boundary Hsource_range Hcoherent Hempty
      (vm_decode_store w imm rs1 rs2) Hsource_fetch Hsource_fetch_bus Hsource_store Hsource_data_bus
      Htyped_source Hevent Hstep Hsource_boundary)
    as (direct_txns & Hdirect & Hfinal_h & Htxns).
  assert (Hdirect_endpoint : hart_labeled_macro_step translate_addr_direct cfg
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) ram_bus h
      (sys_ram sys) (mkHartMacroObservation HRetired direct_txns) h1
      (sys_ram sys1)).
  { rewrite Hfinal_h in Hdirect. exact Hdirect. }
  assert (Houtcome : macro_boundary_outcome
      (mkHartMacroObservation HRetired direct_txns) =
      macro_boundary_outcome (mkHartMacroObservation HRetired typed_txns)) by reflexivity.
  pose proof (scalar_exact_board_cache_repairable_replace_source
      initial_ram disk sectors i sys h s waiting sys1 h1 final trace
      (mkHartMacroObservation HRetired typed_txns)
      (mkHartMacroObservation HRetired direct_txns)
      Hround_original Hdirect_endpoint Houtcome) as Hround'.
  assert (Hobs : mkHartMacroObservation HRetired direct_txns =
      mkHartMacroObservation HRetired
        (event_txns ++ map drain_txn (hart_sbuf source_boundary))).
  { rewrite Htxns. reflexivity. }
  rewrite Hobs in Hround'.
  exists sys1, h1,
    (mkHartMacroObservation HRetired
      (event_txns ++ map drain_txn (hart_sbuf source_boundary))).
  split; [exact Hmemory|].
  split; [exact Hwaiting|].
  split; [reflexivity|].
  split; [exact Hfinal_h|].
  split; [exact Hram|exact Hround'].
Qed.

End GeneratedStoreReplace.
