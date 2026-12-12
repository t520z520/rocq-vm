(** Mixed relaxed safety replay with a generated STORE that may require cache repair. *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge RamWriteAdapter SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SeqMacroOutcome BoardMmioTrace.
From RocqVMProofs.SailEquiv Require Import DirectRelaxedBoard.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPointerMask.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeRelaxedTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaCacheRepairableSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaCacheRepairableRelaxedTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaGeneratedTypedMatcher.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardTaggedMutableRamReplay.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardTaggedCacheRepairSafeTrace.

From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardMixedGeneratedObservedSafeTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaGeneratedStoreCacheRepairable.

Import ListNotations.
Open Scope Z_scope.

Section GeneratedObservedRepairableSafeTrace.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).
Context (observed_admission : macro_input -> ST.regstate -> SailPhysicalMemory -> Prop).
Context (observed_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors observed_admission).
Local Notation node_input := (@repair_node_input _ initial_ram disk sectors).
Local Notation node_start_sys := (@repair_node_start_sys _ initial_ram disk sectors).
Local Notation node_start_h := (@repair_node_start_h _ initial_ram disk sectors).
Local Notation node_observation := (@repair_node_observation _ initial_ram disk sectors).
Local Notation node_pre_repair_sys := (@repair_node_pre_repair_sys _ initial_ram disk sectors).
Local Notation node_pre_repair_h := (@repair_node_pre_repair_h _ initial_ram disk sectors).
Local Notation node_sail_boundary := (@repair_node_sail_boundary _ initial_ram disk sectors).
Local Notation node_mmio := (@repair_node_mmio _ initial_ram disk sectors).

Local Notation store_admission :=
  (scalar_exact_board_generated_store_repair_admission initial_ram disk sectors).
Local Notation mixed_admission :=
  (generated_observed_repair_admission initial_ram disk sectors observed_admission store_admission).

Theorem scalar_exact_board_generated_observed_store_safe_trace
    (safe : (bool * ST.regstate * SailPhysicalMemory * list SailEvent) ->
      HartMacroObservation -> list BusTxn -> Prop)
    s mem tagged boundaries sf memf (sys : SysState) (h : HartState) :
  tagged_sail_macro_schedule generated_observed_repair_tag
    mixed_admission s mem tagged boundaries sf memf ->
  mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) ->
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_pmm_disabled s PrivM ->
  (forall node : scalar_exact_board_cache_repairable_trace_node initial_ram disk sectors,
    clos_refl_trans SysState
      (relaxed_sail_board_step (sail_rva20s64_board_config 0x80000000))
      sys (node_start_sys node) ->
    scalar_exact_board_ram_relaxed_trace_round
      (node_start_sys node) (node_start_h node) (node_observation node)
      (node_pre_repair_sys node) (node_pre_repair_h node) ->
    safe (node_sail_boundary node) (node_observation node) (node_mmio node)) ->
  exists sysf hf observations nodes,
    scalar_exact_board_cache_repairable_schedule initial_ram disk sectors
      sys h s (map snd tagged) boundaries observations sysf hf /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sysf hf sf /\
    scalar_pmm_disabled sf PrivM /\
    memf = mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf) /\
    scalar_exact_board_cache_repairable_relaxed_trace_schedule initial_ram disk sectors
      sys h s nodes sysf hf /\
    map node_input nodes = map snd tagged /\
    map node_sail_boundary nodes = boundaries /\
    map node_observation nodes = observations /\
    Forall (fun node => safe (node_sail_boundary node) (node_observation node)
      (node_mmio node)) nodes /\
    clos_refl_trans SysState
      (relaxed_sail_board_step (sail_rva20s64_board_config 0x80000000)) sys sysf.
Proof.
  intros Hcert Hmem Hboundary Hpmm Hsafe.
  exact (@scalar_exact_board_generated_observed_repairable_safe_trace _
    initial_ram disk sectors observed_admission observed_matcher store_admission
    (scalar_exact_board_generated_store_repair_matcher initial_ram disk sectors)
    safe s mem tagged boundaries sf memf sys h Hcert Hmem Hboundary Hpmm Hsafe).
Qed.

End GeneratedObservedRepairableSafeTrace.
