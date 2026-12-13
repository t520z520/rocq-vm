(** Project cache-repairable actual rounds to a typed relaxed trace while
    retaining each exact macro observation and the separate source repair. *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import RamWriteAdapter.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace.
From RocqVMProofs.SailEquiv Require Import DirectRelaxedBoard.
From RocqVMProofs.SailEquiv Require Import DirectRelaxedMacro.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeRelaxedTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaCacheRepairableRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaCacheRepairableSchedule.

Import ListNotations.
Open Scope Z_scope.

Section CacheRepairableRelaxedTrace.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition full_boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

(** A node stores both stages explicitly: the actual macro/source round ends
    at [pre_repair_sys, pre_repair_h], then the silent source repair reaches
    [repaired_sys, repaired_h].  MMIO is the canonical projection of the
    observed macro bus trace. *)
Record scalar_exact_board_cache_repairable_trace_node := {
  repair_node_input : macro_input;
  repair_node_start_sys : SysState;
  repair_node_start_h : HartState;
  repair_node_start_s : ST.regstate;
  repair_node_waiting : bool;
  repair_node_final_s : ST.regstate;
  repair_node_final_mem : SailPhysicalMemory;
  repair_node_trace : list SailEvent;
  repair_node_observation : HartMacroObservation;
  repair_node_mmio : list BusTxn;
  repair_node_pre_repair_sys : SysState;
  repair_node_pre_repair_h : HartState;
  repair_node_repaired_sys : SysState;
  repair_node_repaired_h : HartState;
  repair_node_actual_sail_run : sail_macro_step handle
    (input_step_no repair_node_input) (input_exit_wait repair_node_input)
    (input_tick repair_node_input) repair_node_start_s
    (board_memory repair_node_start_sys) repair_node_waiting
    repair_node_final_s repair_node_final_mem repair_node_trace;
  repair_node_round : scalar_exact_board_cache_repairable_round
    initial_ram disk sectors repair_node_input repair_node_start_sys
    repair_node_start_h repair_node_start_s repair_node_waiting
    repair_node_pre_repair_sys repair_node_pre_repair_h repair_node_final_s
    repair_node_trace repair_node_observation;
  repair_node_relaxed_trace : scalar_exact_board_ram_relaxed_trace_round
    repair_node_start_sys repair_node_start_h repair_node_observation
    repair_node_pre_repair_sys repair_node_pre_repair_h;
  repair_node_mmio_projection : repair_node_mmio =
    board_mmio_trace board (macro_bus_trace repair_node_observation);
  repair_node_silent_source_repair : sys_step board repair_node_pre_repair_sys
    EvSilent repair_node_repaired_sys;
  repair_node_memory_preserved : board_memory repair_node_repaired_sys =
    board_memory repair_node_pre_repair_sys;
  repair_node_post_repair_boundary : full_boundary repair_node_repaired_sys
    repair_node_repaired_h repair_node_final_s
}.

Definition repair_node_sail_boundary (node : scalar_exact_board_cache_repairable_trace_node) :=
  (repair_node_waiting node, repair_node_final_s node,
    repair_node_final_mem node, repair_node_trace node).

Inductive scalar_exact_board_cache_repairable_relaxed_trace_schedule :
    SysState -> HartState -> ST.regstate ->
    list scalar_exact_board_cache_repairable_trace_node -> SysState -> HartState -> Prop :=
| CacheRepairableRelaxedTraceDone sys h s :
    scalar_exact_board_cache_repairable_relaxed_trace_schedule sys h s [] sys h
| CacheRepairableRelaxedTraceNext sys h s node nodes sysf hf :
    repair_node_start_sys node = sys ->
    repair_node_start_h node = h ->
    repair_node_start_s node = s ->
    scalar_exact_board_cache_repairable_relaxed_trace_schedule
      (repair_node_repaired_sys node) (repair_node_repaired_h node)
      (repair_node_final_s node) nodes sysf hf ->
    scalar_exact_board_cache_repairable_relaxed_trace_schedule sys h s
      (node :: nodes) sysf hf.

Local Lemma cache_repairable_round_has_relaxed_trace
    i sys h s waiting sys1 h1 s1 trace observation :
  scalar_exact_board_cache_repairable_round initial_ram disk sectors
    i sys h s waiting sys1 h1 s1 trace observation ->
  scalar_exact_board_ram_relaxed_trace_round sys h observation sys1 h1.
Proof.
  intros [Hsource _ Hclocked _ _].
  unfold scalar_exact_board_ram_relaxed_trace_round.
  split.
  - split.
    + exact (direct_hart_macro_in_relaxed_cache _ _ _ _ _ _ _ _ _ Hsource).
    + exact (direct_hart_macro_reproduced_by_relaxed_steps _ _ _ _ _ _ _ _ _ Hsource).
  - destruct Hclocked as [[Hsilent _ _] _].
    exact (sail_board_silent_schedule_in_relaxed_board board sys sys1 eq_refl Hsilent).
Qed.

(** The output list preserves the actual Sail trace, typed source observation,
    MMIO projection, and both pre-/post-repair source endpoints per round. *)
Theorem scalar_exact_board_cache_repairable_schedule_to_relaxed_trace
    sys h s inputs boundaries observations sysf hf :
  scalar_exact_board_cache_repairable_schedule initial_ram disk sectors
    sys h s inputs boundaries observations sysf hf ->
  exists nodes,
    scalar_exact_board_cache_repairable_relaxed_trace_schedule
      sys h s nodes sysf hf /\
    map repair_node_input nodes = inputs /\
    map repair_node_sail_boundary nodes = boundaries /\
    map repair_node_observation nodes = observations.
Proof.
  intro Hschedule.
  induction Hschedule as [sys h s | sys h s i waiting sys1 h1 s1 trace observation
    sys2 h2 inputs boundaries observations sysf hf Hrun Hmem Hround Hrepair Hinv Htail IH].
  - exists []. split; [constructor|]. repeat split.
  - destruct IH as (nodes & Hnodes & Hinputs & Hboundaries & Hobservations).
    set (node := {| repair_node_input := i;
      repair_node_start_sys := sys;
      repair_node_start_h := h;
      repair_node_start_s := s;
      repair_node_waiting := waiting;
      repair_node_final_s := s1;
      repair_node_final_mem := board_memory sys1;
      repair_node_trace := trace;
      repair_node_observation := observation;
      repair_node_mmio := board_mmio_trace board (macro_bus_trace observation);
      repair_node_pre_repair_sys := sys1;
      repair_node_pre_repair_h := h1;
      repair_node_repaired_sys := sys2;
      repair_node_repaired_h := h2;
      repair_node_actual_sail_run := Hrun;
      repair_node_round := Hround;
      repair_node_relaxed_trace := cache_repairable_round_has_relaxed_trace
        i sys h s waiting sys1 h1 s1 trace observation Hround;
      repair_node_mmio_projection := eq_refl;
      repair_node_silent_source_repair := Hrepair;
      repair_node_memory_preserved := eq_sym Hmem;
      repair_node_post_repair_boundary := Hinv |}).
    exists (node :: nodes).
    split.
    + econstructor; [reflexivity|reflexivity|reflexivity|exact Hnodes].
    + cbn [map]. rewrite Hinputs, Hboundaries, Hobservations. repeat split.
Qed.

Theorem scalar_exact_board_cache_repairable_relaxed_trace_reaches_final
    sys h s nodes sysf hf :
  scalar_exact_board_cache_repairable_relaxed_trace_schedule
    sys h s nodes sysf hf ->
  clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf.
Proof.
  induction 1 as [sys h s | sys h s node nodes sysf hf Hstart_sys
    Hstart_h Hstart_s Htail IH].
  - apply rt_refl.
  - subst.
    destruct (repair_node_relaxed_trace node) as [_ Hmacro_path].
    eapply rt_trans; [exact Hmacro_path|].
    eapply rt_trans.
    + eapply sail_board_silent_step_in_relaxed_board; [reflexivity|].
      exact (repair_node_silent_source_repair node).
    + exact IH.
Qed.

Theorem scalar_exact_board_cache_repairable_relaxed_trace_safety
    origin sys h s nodes sysf hf
    (safe : (bool * ST.regstate * SailPhysicalMemory * list SailEvent) ->
      HartMacroObservation -> list BusTxn -> Prop) :
  (forall node : scalar_exact_board_cache_repairable_trace_node,
    clos_refl_trans SysState (relaxed_sail_board_step board) origin
      (repair_node_start_sys node) ->
    scalar_exact_board_ram_relaxed_trace_round
      (repair_node_start_sys node) (repair_node_start_h node)
      (repair_node_observation node) (repair_node_pre_repair_sys node)
      (repair_node_pre_repair_h node) ->
    safe (repair_node_sail_boundary node) (repair_node_observation node)
      (repair_node_mmio node)) ->
  scalar_exact_board_cache_repairable_relaxed_trace_schedule
    sys h s nodes sysf hf ->
  clos_refl_trans SysState (relaxed_sail_board_step board) origin sys ->
  Forall (fun node =>
    safe (repair_node_sail_boundary node) (repair_node_observation node)
      (repair_node_mmio node)) nodes.
Proof.
  intros Hsafe Hschedule.
  induction Hschedule as [sys h s | sys h s node nodes sysf hf Hstart_sys
    Hstart_h Hstart_s Htail IH]; intro Hreach.
  - constructor.
  - subst. constructor.
    + exact (Hsafe node Hreach (repair_node_relaxed_trace node)).
    + apply IH.
      destruct (repair_node_relaxed_trace node) as [_ Hmacro_path].
      eapply rt_trans; [exact Hreach|].
      eapply rt_trans; [exact Hmacro_path|].
      eapply sail_board_silent_step_in_relaxed_board; [reflexivity|].
      exact (repair_node_silent_source_repair node).
Qed.

End CacheRepairableRelaxedTrace.
