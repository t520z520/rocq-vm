(** * Relate the exact RAM labels to the generated instruction-boundary outcomes *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus SailScalarPhysicalBus
  SeqMacroOutcome ScheduledOutcomeUniqueness ScalarAccessBoardExactPmaRamOutcomeSchedule.

Open Scope Z_scope.

Section RamOutcomeProjection.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_ram_outcome_schedule_projects_outcomes
    sys h s inputs boundaries observations sysf hf :
  scalar_exact_board_ram_outcome_schedule initial_ram disk sectors
    sys h s inputs boundaries observations sysf hf ->
  sail_schedule_outcomes handle s (board_memory sys) inputs boundaries
    (map macro_boundary_outcome observations).
Proof.
  intro Hreplay.
  induction Hreplay as [sys h s | sys h s i waiting sys1 h1 s1 trace observation
      inputs boundaries observations sysf hf Hrun Hround Hrest IH].
  - constructor.
  - destruct Hround as [_ Hobserved _ _ _].
    econstructor; [exact Hrun|exact Hobserved|exact IH].
Qed.

Theorem scalar_exact_board_ram_outcome_schedule_agrees_with_sail
    sys h s inputs boundaries observations sysf hf sail_outcomes :
  scalar_exact_board_ram_outcome_schedule initial_ram disk sectors
    sys h s inputs boundaries observations sysf hf ->
  sail_schedule_outcomes handle s (board_memory sys) inputs boundaries sail_outcomes ->
  map macro_boundary_outcome observations = sail_outcomes.
Proof.
  intros Hreplay Hsail.
  eapply sail_schedule_outcomes_unique; [|exact Hsail].
  exact (scalar_exact_board_ram_outcome_schedule_projects_outcomes
    sys h s inputs boundaries observations sysf hf Hreplay).
Qed.

End RamOutcomeProjection.
