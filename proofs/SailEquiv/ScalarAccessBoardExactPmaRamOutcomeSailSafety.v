(** Transfer safety over complete relaxed RAM traces to certified Sail runs. *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  MacroSchedule SeqMacroOutcome BoardMmioTrace SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaRamOutcomeRelaxedTrace
  ScalarAccessBoardExactPmaRamOutcomeSailRelaxed.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition observed_round (observation : HartMacroObservation) :=
  (macro_boundary_outcome observation, board_mmio_trace board (macro_bus_trace observation)).

Theorem scalar_exact_board_certified_sail_schedule_transfers_ram_safety
    `{FloatOps} ram disk sectors sys h s inputs boundaries observations sysf hf
    admissible sail_boundaries sf memf (safe : RamState -> list (HartOutcome * list BusTxn) -> Prop) :
  scalar_exact_board_ram_outcome_schedule ram disk sectors
    sys h s inputs boundaries observations sysf hf ->
  sail_macro_schedule (sail_scalar_physical_effects board) admissible
    s (memory sys) inputs sail_boundaries sf memf ->
  (forall rounds after last_hart,
    scalar_exact_board_ram_relaxed_trace_schedule sys h rounds after last_hart ->
    safe (sys_ram after) (map (fun round => (macro_boundary_outcome (fst round), snd round)) rounds)) ->
  safe (sail_main_ram memf) (map observed_round observations).
Proof.
  intros Htyped Hsail Hsafe.
  destruct (scalar_exact_board_certified_sail_schedule_has_relaxed_trace
    ram disk sectors sys h s inputs boundaries observations sysf hf
    admissible sail_boundaries sf memf Htyped Hsail) as (_ & _ & -> & Hrelaxed).
  specialize (Hsafe _ sysf hf Hrelaxed).
  rewrite map_map in Hsafe.
  exact Hsafe.
Qed.
