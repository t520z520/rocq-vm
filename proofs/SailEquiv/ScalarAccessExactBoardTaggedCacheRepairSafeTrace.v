(** Tagged replay followed by its repairable relaxed-trace projection and
    per-node safety transfer.  The returned equalities keep Sail boundaries,
    source observations, and the final RAM-backed Sail memory explicit. *)
From Stdlib Require Import List Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From Riscv Require sail_riscv_types.
From SailStdpp Require Import Values.
From RocqVMProofs.SailEquiv Require Import RamWriteAdapter MacroSchedule SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import DirectRelaxedBoard.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPointerMask.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardTaggedMutableRamReplay.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaCacheRepairableSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeRelaxedTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardTaggedCacheRepairReplay.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaCacheRepairableRelaxedTrace.
Import ListNotations.

Section TaggedCacheRepairSafeTrace.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Local Notation node_input := (@repair_node_input _ initial_ram disk sectors).
Local Notation node_start_sys := (@repair_node_start_sys _ initial_ram disk sectors).
Local Notation node_start_h := (@repair_node_start_h _ initial_ram disk sectors).
Local Notation node_observation := (@repair_node_observation _ initial_ram disk sectors).
Local Notation node_pre_repair_sys := (@repair_node_pre_repair_sys _ initial_ram disk sectors).
Local Notation node_pre_repair_h := (@repair_node_pre_repair_h _ initial_ram disk sectors).
Local Notation node_sail_boundary := (@repair_node_sail_boundary _ initial_ram disk sectors).
Local Notation node_mmio := (@repair_node_mmio _ initial_ram disk sectors).

Variable Tag : Type.
Variable admission : Tag -> macro_input -> sail_riscv_types.regstate -> SailPhysicalMemory -> Prop.
Variable safe : (bool * sail_riscv_types.regstate * SailPhysicalMemory * list SailEvent) ->
  HartMacroObservation -> list BusTxn -> Prop.

Theorem tagged_cache_repairable_trace_safety
    (providers : forall tag,
      scalar_exact_board_cache_repairable_matcher initial_ram disk sectors (admission tag))
    s mem tagged boundaries sf memf (sys : SysState) (h : HartState) :
  tagged_sail_macro_schedule Tag admission s mem tagged boundaries sf memf ->
  mem = board_memory sys ->
  boundary sys h s ->
  scalar_pmm_disabled s PrivM ->
  (forall node : scalar_exact_board_cache_repairable_trace_node initial_ram disk sectors,
    clos_refl_trans SysState (relaxed_sail_board_step board) sys
      (node_start_sys node) ->
    scalar_exact_board_ram_relaxed_trace_round
      (node_start_sys node) (node_start_h node)
      (node_observation node) (node_pre_repair_sys node)
      (node_pre_repair_h node) ->
    safe (node_sail_boundary node) (node_observation node)
      (node_mmio node)) ->
  exists sysf hf observations nodes,
    scalar_exact_board_cache_repairable_schedule initial_ram disk sectors
      sys h s (map snd tagged) boundaries observations sysf hf /\
    boundary sysf hf sf /\
    scalar_pmm_disabled sf PrivM /\
    memf = board_memory sysf /\
    scalar_exact_board_cache_repairable_relaxed_trace_schedule initial_ram disk sectors
      sys h s nodes sysf hf /\
    map node_input nodes = map snd tagged /\
    map node_sail_boundary nodes = boundaries /\
    map node_observation nodes = observations /\
    Forall (fun node =>
      safe (node_sail_boundary node) (node_observation node)
        (node_mmio node)) nodes /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf.
Proof.
  intros Htagged Hmem Hboundary Hpmm Hsafe.
  destruct (replay_tagged_cache_repairable_schedule
      initial_ram disk sectors Tag admission providers
      s mem tagged boundaries sf memf Htagged sys h Hmem Hboundary Hpmm)
    as (sysf & hf & observations & Hschedule & Hfinal & Hpmmf & Hmemf & _).
  destruct (scalar_exact_board_cache_repairable_schedule_to_relaxed_trace
      initial_ram disk sectors sys h s (map snd tagged) boundaries observations sysf hf
      Hschedule)
    as (nodes & Hnodes & Hinputs & Hboundaries & Hobservations).
  pose proof (scalar_exact_board_cache_repairable_relaxed_trace_safety
      initial_ram disk sectors sys sys h s nodes sysf hf safe
      Hsafe Hnodes ltac:(apply rt_refl)) as Hsafe_all.
  pose proof (scalar_exact_board_cache_repairable_relaxed_trace_reaches_final
      initial_ram disk sectors sys h s nodes sysf hf Hnodes) as Hpath.
  exists sysf, hf, observations, nodes.
  split; [exact Hschedule|].
  split; [exact Hfinal|].
  split; [exact Hpmmf|].
  split; [exact Hmemf|].
  split; [exact Hnodes|].
  split; [exact Hinputs|].
  split; [exact Hboundaries|].
  split; [exact Hobservations|].
  split; [exact Hsafe_all|exact Hpath].
Qed.

End TaggedCacheRepairSafeTrace.
