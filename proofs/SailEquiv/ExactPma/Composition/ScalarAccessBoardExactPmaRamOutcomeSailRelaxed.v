(** Replay a generated Sail schedule whose inputs have a typed RAM certificate. *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  MacroSchedule SeqMacroOutcome BoardMmioTrace SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaRamOutcomeScheduleAppend
  ScalarAccessBoardExactPmaRamOutcomeSailSchedule
  ScalarAccessBoardExactPmaRamOutcomeRelaxedTrace.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_certified_sail_schedule_has_relaxed_trace
    `{FloatOps} ram disk sectors sys h s inputs boundaries observations sysf hf
    admissible sail_boundaries sf memf :
  scalar_exact_board_ram_outcome_schedule ram disk sectors
    sys h s inputs boundaries observations sysf hf ->
  sail_macro_schedule (sail_scalar_physical_effects board) admissible
    s (memory sys) inputs sail_boundaries sf memf ->
  sail_boundaries = boundaries /\
  sf = scalar_ram_outcome_last_state s boundaries /\
  memf = memory sysf /\
  scalar_exact_board_ram_relaxed_trace_schedule sys h
    (map (fun observation =>
      (observation, board_mmio_trace board (macro_bus_trace observation))) observations)
    sysf hf.
Proof.
  intros Htyped Hsail.
  destruct (scalar_exact_board_ram_outcome_schedule_matches_sail_schedule
    ram disk sectors sys h s inputs boundaries observations sysf hf
    admissible sail_boundaries sf memf Htyped Hsail) as (Hbounds & Hstate & Hmem).
  split; [exact Hbounds|].
  split; [exact Hstate|].
  split; [exact Hmem|].
  exact (scalar_exact_board_ram_outcome_schedule_has_relaxed_trace
    ram disk sectors sys h s inputs boundaries observations sysf hf Htyped).
Qed.
