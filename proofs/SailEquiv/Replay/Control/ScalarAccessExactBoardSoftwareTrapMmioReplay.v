(** Cold-reset replay of labelled integer, software-trap and MMIO rounds. *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus
  SailScalarPhysicalBus MacroSchedule SeqMacroOutcome DirectRelaxedBoard ScalarAccessPointerMask
  ScheduledOutcomeUniqueness
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaMmioTraceReplay ScalarAccessBoardExactPmaMmioRelaxedTrace
  ScalarAccessExactBoardIntegerSpecialMmioReplay
  ScalarAccessBoardExactPmaCertifiedMatcherReplay ScalarAccessExactBoardSpecialControlMmioReplay
  ScalarAccessBoardExactPmaGeneratedSoftwareTrap
  ScalarAccessBoardExactPmaLabelledMmioTraceReplay.

Open Scope Z_scope.

Section SoftwareTrapMmioReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_software_trap_mmio_input i s mem : Prop :=
  scalar_exact_board_generated_software_trap_input i s mem \/
  (scalar_exact_board_generated_compressed_breakpoint_input i s mem \/
   scalar_exact_board_integer_special_mmio_input initial_ram disk sectors
     (scalar_exact_board_labelled_memory_csr_mmio_input initial_ram disk sectors) i s mem).

Theorem scalar_exact_board_software_trap_mmio_matcher :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    scalar_exact_board_software_trap_mmio_input.
Proof.
  unfold scalar_exact_board_software_trap_mmio_input.
  apply scalar_exact_board_mmio_trace_matcher_union.
  - apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome.
    apply scalar_exact_board_generated_software_trap_ram_outcome_matcher.
  - apply scalar_exact_board_mmio_trace_matcher_union.
    + apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome.
      apply scalar_exact_board_generated_compressed_breakpoint_ram_outcome_matcher.
    + apply scalar_exact_board_integer_special_mmio_matcher.
      apply scalar_exact_board_labelled_memory_csr_mmio_matcher.
Qed.

Corollary scalar_exact_board_replay_software_trap_mmio_from_reset
    inputs boundaries sf memf :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  sail_macro_schedule (sail_scalar_physical_effects board)
    scalar_exact_board_software_trap_mmio_input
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
    initial_ram disk sectors scalar_exact_board_software_trap_mmio_input
    inputs boundaries sf memf scalar_exact_board_software_trap_mmio_matcher Hschedule)
    as (sysf & hf & observations & Htrace & Hboard & Hboundary & Hmemory).
  exists sysf, hf, observations. split; [exact Htrace|].
  split.
  - exact (scalar_exact_board_mmio_trace_schedule_projects_outcomes initial_ram disk sectors
      sys0 h0 s0 inputs boundaries observations sysf hf Htrace).
  - split; [|exact (conj Hboard (conj Hboundary Hmemory))].
    exact (scalar_exact_board_mmio_trace_schedule_has_relaxed_trace initial_ram disk sectors
      sys0 h0 s0 inputs boundaries observations sysf hf Htrace).
Qed.

End SoftwareTrapMmioReplay.
