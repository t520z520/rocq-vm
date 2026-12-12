(** Mixed replay coverage for ordinary memory, atomic and fetch-fault rounds. *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus
  SailScalarPhysicalBus MacroSchedule ScheduledOutcomeUniqueness DirectRelaxedBoard ScalarAccessPointerMask
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaMmioRelaxedTrace
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule SeqMacroOutcome
  ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaCertifiedMatcherReplay
  ScalarAccessExactBoardSpecialControlMmioReplay
  ScalarAccessExactBoardSoftwareTrapMmioReplay
  ScalarAccessExactBoardWfiWakeGeneratedMatcher
  ScalarAccessBoardExactPmaRawDecodedDataTrapOutcomeSchedule
  ScalarAccessBoardExactPmaObservedXretPartition
  ScalarAccessBoardExactPmaObservedTypedAtomicSchedule.

Open Scope Z_scope.

Section MemoryAtomicTrapMmioReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Lemma scalar_exact_board_fetch_fault_ram_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_fetch_fault_admissible.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant _ Hadmit Hrun.
  destruct (scalar_exact_board_match_fetch_fault_round_with_controls
    initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hadmit Hrun)
    as (sys' & h' & (Hclock & txns & exc & fva & tlb & _ & Hsource & Hlabel)
      & Hboundary & Hmem & Hcontrols).
  exists sys', h', (mkHartMacroObservation (HTrap false (exception_code exc) fva) txns).
  split; [exact Hmem|]. constructor; assumption.
Qed.

Definition scalar_exact_board_memory_atomic_trap_mmio_input i s mem : Prop :=
  scalar_exact_board_generated_wfi_wake_admissible i s mem \/
  scalar_exact_board_software_trap_mmio_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_xret_partition_input i s mem \/
  scalar_exact_board_ram_outcome_schedule_with_raw_data_traps_input
    initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_typed_lr_input i s mem \/
  scalar_exact_board_observed_typed_sc_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_typed_amo_input initial_ram disk sectors i s mem \/
  scalar_exact_board_fetch_fault_admissible i s mem.

Theorem scalar_exact_board_memory_atomic_trap_mmio_matcher :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    scalar_exact_board_memory_atomic_trap_mmio_input.
Proof.
  unfold scalar_exact_board_memory_atomic_trap_mmio_input.
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome;
     apply scalar_exact_board_generated_wfi_wake_ram_outcome_matcher|].
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_software_trap_mmio_matcher|].
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome;
     apply scalar_exact_board_observed_xret_partition_ram_outcome_matcher|].
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome;
     apply scalar_exact_board_ram_outcome_schedule_with_raw_data_traps_matcher|].
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome;
     apply scalar_exact_board_observed_typed_lr_outcome_matcher|].
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome;
     apply scalar_exact_board_observed_typed_sc_outcome_matcher|].
  apply scalar_exact_board_mmio_trace_matcher_union;
    apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome.
  - apply scalar_exact_board_observed_typed_amo_outcome_matcher.
  - apply scalar_exact_board_fetch_fault_ram_outcome_matcher.
Qed.

Corollary scalar_exact_board_replay_memory_atomic_trap_mmio_from_reset
    inputs boundaries sf memf :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  sail_macro_schedule (sail_scalar_physical_effects board)
    scalar_exact_board_memory_atomic_trap_mmio_input
    s0 (memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_mmio_trace_schedule initial_ram disk sectors sys0
      h0 s0 inputs boundaries observations sysf hf /\
    sail_schedule_outcomes (sail_scalar_physical_effects board) s0 (memory sys0)
      inputs boundaries (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    scalar_exact_board_mmio_relaxed_trace_schedule sys0 h0 observations sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    (scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sysf hf sf /\
      scalar_pmm_disabled sf PrivM) /\
    memf = memory sysf.
Proof.
  intros board sys0 h0 s0 memory Hschedule.
  destruct (scalar_exact_board_replay_mmio_trace_schedule_from_reset_with_matcher
    initial_ram disk sectors scalar_exact_board_memory_atomic_trap_mmio_input
    inputs boundaries sf memf scalar_exact_board_memory_atomic_trap_mmio_matcher Hschedule)
    as (sysf & hf & observations & Htrace & Hboard & Hboundary & Hmemory).
  exists sysf, hf, observations. split; [exact Htrace|].
  split.
  - exact (scalar_exact_board_mmio_trace_schedule_projects_outcomes initial_ram disk sectors
      sys0 h0 s0 inputs boundaries observations sysf hf Htrace).
  - split; [|exact (conj Hboard (conj Hboundary Hmemory))].
    exact (scalar_exact_board_mmio_trace_schedule_has_relaxed_trace initial_ram disk sectors
      sys0 h0 s0 inputs boundaries observations sysf hf Htrace).
Qed.

End MemoryAtomicTrapMmioReplay.
