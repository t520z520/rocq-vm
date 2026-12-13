(** Replay an admitted Sail RAM schedule with typed observations in the relaxed model. *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  MacroSchedule SeqMacroOutcome BoardMmioTrace SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessPointerMask
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaRamOutcomeRelaxedTrace.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_replay_admitted_ram_schedule_in_relaxed_model
    `{FloatOps} ram disk sectors admissible inputs boundaries sf memf :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  scalar_exact_board_ram_outcome_matcher ram disk sectors admissible ->
  sail_macro_schedule (sail_scalar_physical_effects board) admissible
    s (memory sys) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_ram_outcome_schedule ram disk sectors
      sys h s inputs boundaries observations sysf hf /\
    scalar_exact_board_ram_relaxed_trace_schedule sys h
      (map (fun observation =>
        (observation, board_mmio_trace board (macro_bus_trace observation))) observations)
      sysf hf /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sysf hf sf /\
    scalar_pmm_disabled sf PrivM /\ memf = memory sysf.
Proof.
  intros sys h s Hmatcher Hsail.
  destruct (scalar_exact_board_replay_ram_outcome_schedule_from_reset ram disk
    sectors admissible inputs boundaries sf memf Hmatcher Hsail)
    as (sysf & hf & observations & Hschedule & Hfinal).
  exists sysf, hf, observations.
  split; [exact Hschedule|].
  split; [|exact Hfinal].
  exact (scalar_exact_board_ram_outcome_schedule_has_relaxed_trace
    ram disk sectors sys h s inputs boundaries observations sysf hf Hschedule).
Qed.
