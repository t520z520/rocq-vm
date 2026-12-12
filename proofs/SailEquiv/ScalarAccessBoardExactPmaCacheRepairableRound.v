(** Repairable RAM rounds: preserve the actual macro endpoint, then append the
    exact board's silent coherent-cache repair as a separate step. *)
From Stdlib Require Import ZArith Relations Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailMacroOutcome.
From RocqVMProofs.SailEquiv Require Import BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardBoundaryComposition.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardSilentICacheEvictionBoundary.
From RocqVMProofs.SailEquiv Require Import ICacheCoherentSubset.
From RocqVMProofs.SailEquiv Require Import DirectRelaxedBoard.

Open Scope Z_scope.

Section CacheRepairableRound.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

(** The weak pre-repair endpoint deliberately omits only source I-cache
    coherence. Reachability and the full exact source/Sail boundary remain. *)
Definition scalar_exact_board_weak_repair_boundary sys h s : Prop :=
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys /\
  R_scalar_exact_board_boundary 0x80000000 sys h s.

Record scalar_exact_board_cache_repairable_round
    i sys h s waiting sys1 h1 s1 trace observation : Prop := {
  repairable_round_source : hart_labeled_macro_step translate_addr_direct cfg
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
    observation h1 (sys_ram sys1);
  repairable_round_observed : sail_macro_observes_hart_outcome handle
    (input_step_no i) (input_exit_wait i) s (board_memory sys) waiting trace
    (macro_boundary_outcome observation);
  repairable_round_clocked : scalar_board_clocked_macro_execution board
    (input_step_no i) sys h s sys1 h1 s1;
  repairable_round_pre_repair_boundary : scalar_exact_board_weak_repair_boundary sys1 h1 s1;
  repairable_round_controls : scalar_board_controls_preserved s s1
}.

(** Existing typed rounds embed into the repairable interface by forgetting
    the endpoint coherence conjunct. The source endpoint is still sys1,h1. *)
Theorem scalar_exact_board_cache_repairable_of_typed
    i sys h s waiting sys1 h1 s1 trace observation :
  scalar_exact_board_ram_outcome_round initial_ram disk sectors
    i sys h s waiting sys1 h1 s1 trace observation ->
  scalar_exact_board_cache_repairable_round
    i sys h s waiting sys1 h1 s1 trace observation.
Proof.
  intros [Hsource Hobserved Hclocked Hinv Hcontrols].
  constructor; [exact Hsource|exact Hobserved|exact Hclocked| |exact Hcontrols].
  unfold scalar_exact_board_weak_repair_boundary.
  split; [exact (proj1 Hinv)|exact (proj2 (proj2 Hinv))].
Qed.

(** One typed macro plus its explicit silent repair gives a relaxed-board
    path to the repaired endpoint. The macro's source/Sail/clock/control
    fields continue to describe the pre-repair endpoint sys1,h1,s1. *)
Theorem scalar_exact_board_cache_repairable_round_relaxed
    i sys h s waiting sys1 h1 s1 trace observation :
  scalar_exact_board_cache_repairable_round
    i sys h s waiting sys1 h1 s1 trace observation ->
  exists sys2 h2,
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sys2 /\
    sys_step board sys1 EvSilent sys2 /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys2 h2 s1 /\
    board_memory sys2 = board_memory sys1.
Proof.
  intros [Hsource Hobserved Hclocked Hweak Hcontrols].
  unfold scalar_exact_board_weak_repair_boundary in Hweak.
  destruct Hweak as [Hreach Hboundary].
  destruct (scalar_exact_board_repair_icache initial_ram disk sectors sys1 h1 s1
    Hreach Hboundary) as [Hrepair Hinv].
  destruct Hclocked as [[Hpath _ _] _].
  exists (scalar_source_board
      (set_icache h1 (icache_coherent_subset (sys_ram sys1) (hart_icache h1)))
      sys1 (sys_ram sys1)),
    (set_icache h1 (icache_coherent_subset (sys_ram sys1) (hart_icache h1))).
  split.
  - eapply rt_trans.
    + eapply sail_board_silent_schedule_in_relaxed_board; [reflexivity|exact Hpath].
    + eapply sail_board_silent_step_in_relaxed_board; [reflexivity|exact Hrepair].
  - split; [exact Hrepair|].
    split; [exact Hinv|reflexivity].
Qed.

End CacheRepairableRound.
