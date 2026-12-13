(** Recover the generated Sail schedule carried by typed RAM rounds. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  MacroSchedule SailScheduleDeterminism SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaRamOutcomeScheduleAppend.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_ram_outcome_schedule_has_sail_schedule
    `{FloatOps} ram disk sectors sys h s inputs boundaries observations sysf hf :
  scalar_exact_board_ram_outcome_schedule ram disk sectors
    sys h s inputs boundaries observations sysf hf ->
  sail_macro_schedule (sail_scalar_physical_effects board) (fun _ _ _ => True)
    s (memory sys) inputs boundaries
    (scalar_ram_outcome_last_state s boundaries) (memory sysf).
Proof.
  induction 1 as [sys h s | sys h s i waiting sys1 h1 s1 trace observation
    inputs boundaries observations sysf hf Hrun _ _ IH].
  - constructor.
  - simpl. apply SailScheduleNext; [exact I|exact Hrun|exact IH].
Qed.

(** Any generated schedule for these inputs has the same boundaries as
    the matched schedule, regardless of its admission predicate. *)
Theorem scalar_exact_board_ram_outcome_schedule_matches_sail_schedule
    `{FloatOps} ram disk sectors sys h s inputs boundaries observations sysf hf
    admissible sail_boundaries sf memf :
  scalar_exact_board_ram_outcome_schedule ram disk sectors
    sys h s inputs boundaries observations sysf hf ->
  sail_macro_schedule (sail_scalar_physical_effects board) admissible
    s (memory sys) inputs sail_boundaries sf memf ->
  sail_boundaries = boundaries /\
  sf = scalar_ram_outcome_last_state s boundaries /\
  memf = memory sysf.
Proof.
  intros Htyped Hsail.
  eapply sail_macro_schedule_deterministic; [exact Hsail|].
  exact (scalar_exact_board_ram_outcome_schedule_has_sail_schedule ram disk sectors
    sys h s inputs boundaries observations sysf hf Htyped).
Qed.
