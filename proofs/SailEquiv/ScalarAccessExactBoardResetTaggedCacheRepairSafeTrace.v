(** Cold-reset specialization of tagged cache-repairable relaxed-trace safety. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From Riscv Require sail_riscv_types.
From RocqVMProofs.SailEquiv Require Import RamWriteAdapter.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPointerMask.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardTaggedMutableRamReplay.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaCacheRepairableSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeRelaxedTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaCacheRepairableRelaxedTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardTaggedCacheRepairSafeTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardMachinePmmLegalize.
From RocqVMProofs.SailEquiv Require Import DirectRelaxedBoard.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary.

Import ListNotations.
Open Scope Z_scope.

Section ResetTaggedCacheRepairSafeTrace.
Context `{FloatOps}.
Context (ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Notation node_input := (@repair_node_input _ ram disk sectors).
Local Notation node_start_sys := (@repair_node_start_sys _ ram disk sectors).
Local Notation node_start_h := (@repair_node_start_h _ ram disk sectors).
Local Notation node_observation := (@repair_node_observation _ ram disk sectors).
Local Notation node_pre_repair_sys := (@repair_node_pre_repair_sys _ ram disk sectors).
Local Notation node_pre_repair_h := (@repair_node_pre_repair_h _ ram disk sectors).
Local Notation node_sail_boundary := (@repair_node_sail_boundary _ ram disk sectors).
Local Notation node_mmio := (@repair_node_mmio _ ram disk sectors).

Variable Tag : Type.
Variable admission : Tag -> macro_input -> sail_riscv_types.regstate -> SailPhysicalMemory -> Prop.
Variable safe : (bool * sail_riscv_types.regstate * SailPhysicalMemory * list SailEvent) ->
  HartMacroObservation -> list BusTxn -> Prop.

Theorem scalar_exact_board_reset_tagged_cache_repairable_trace_safety
    (providers : forall tag,
      scalar_exact_board_cache_repairable_matcher ram disk sectors (admission tag))
    tagged boundaries sf memf :
  tagged_sail_macro_schedule Tag admission
    (scalar_configure_exact_board_pma 0x80000000
      (scalar_board_reset_sail_state 0x80000000))
    (mkSailPhysicalMemory
      (sys_rom (scalar_board_reset_sys 0x80000000 ram disk sectors))
      (sys_ram (scalar_board_reset_sys 0x80000000 ram disk sectors)))
    tagged boundaries sf memf ->
  (forall node : scalar_exact_board_cache_repairable_trace_node ram disk sectors,
    clos_refl_trans SysState
      (relaxed_sail_board_step (sail_rva20s64_board_config 0x80000000))
      (scalar_board_reset_sys 0x80000000 ram disk sectors)
      (node_start_sys node) ->
    scalar_exact_board_ram_relaxed_trace_round
      (node_start_sys node) (node_start_h node)
      (node_observation node) (node_pre_repair_sys node)
      (node_pre_repair_h node) ->
    safe (node_sail_boundary node) (node_observation node)
      (node_mmio node)) ->
  exists sysf hf observations nodes,
    scalar_exact_board_cache_repairable_schedule ram disk sectors
      (scalar_board_reset_sys 0x80000000 ram disk sectors)
      scalar_board_reset_hart
      (scalar_configure_exact_board_pma 0x80000000
        (scalar_board_reset_sail_state 0x80000000))
      (map snd tagged) boundaries observations sysf hf /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sysf hf sf /\
    scalar_pmm_disabled sf PrivM /\
    memf = mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf) /\
    scalar_exact_board_cache_repairable_relaxed_trace_schedule
      ram disk sectors
      (scalar_board_reset_sys 0x80000000 ram disk sectors)
      scalar_board_reset_hart
      (scalar_configure_exact_board_pma 0x80000000
        (scalar_board_reset_sail_state 0x80000000)) nodes sysf hf /\
    map node_input nodes = map snd tagged /\
    map node_sail_boundary nodes = boundaries /\
    map node_observation nodes = observations /\
    Forall (fun node =>
      safe (node_sail_boundary node) (node_observation node)
        (node_mmio node)) nodes /\
    clos_refl_trans SysState
      (relaxed_sail_board_step (sail_rva20s64_board_config 0x80000000))
      (scalar_board_reset_sys 0x80000000 ram disk sectors) sysf.
Proof.
  intros Htagged Hsafe.
  set (sys := scalar_board_reset_sys 0x80000000 ram disk sectors).
  set (s0 := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000)).
  assert (Hboundary : scalar_exact_board_fetch_fault_invariant ram disk sectors
      sys scalar_board_reset_hart s0).
  { unfold scalar_exact_board_fetch_fault_invariant, sys, s0.
    split; [apply rt_refl|].
    split; [apply icache_byte_matches_ram_empty|].
    apply scalar_exact_board_boundary_from_reset. lia. }
  assert (Hpmm : scalar_pmm_disabled s0 PrivM).
  { unfold s0. apply scalar_exact_board_reset_machine_pmm_disabled. }
  exact (@tagged_cache_repairable_trace_safety
    _ ram disk sectors Tag admission safe providers
    s0
    (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
    tagged boundaries sf memf sys scalar_board_reset_hart
    Htagged eq_refl Hboundary Hpmm Hsafe).
Qed.

End ResetTaggedCacheRepairSafeTrace.
