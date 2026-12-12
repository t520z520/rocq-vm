(** Identify a generated mixed RAM/MMIO schedule with its certified relaxed trace. *)
From Stdlib Require Import List ZArith.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SailScheduleDeterminism
  SeqMacroOutcome ScheduledOutcomeUniqueness
  ScalarAccessBoardExactPmaMmioTraceReplay ScalarAccessBoardExactPmaMmioRelaxedTrace
  ScalarAccessBoardExactPmaRamOutcomeScheduleAppend.

Local Notation handle := ScalarAccessBoardExactPmaMmioTraceReplay.handle.
Local Notation memory := ScalarAccessBoardExactPmaMmioTraceReplay.board_memory.

Theorem scalar_exact_board_mmio_trace_schedule_has_sail_schedule
    `{FloatOps} ram disk sectors sys h s inputs boundaries observations sysf hf :
  scalar_exact_board_mmio_trace_schedule ram disk sectors
    sys h s inputs boundaries observations sysf hf ->
  sail_macro_schedule handle (fun _ _ _ => True) s (memory sys) inputs boundaries
    (scalar_ram_outcome_last_state s boundaries) (memory sysf).
Proof.
  induction 1 as [sys h s | sys h s i waiting sys1 h1 s1 trace observation
    inputs boundaries observations sysf hf Hrun _ _ IH].
  - constructor.
  - simpl. apply SailScheduleNext; [exact I|exact Hrun|exact IH].
Qed.

Theorem scalar_exact_board_certified_sail_mmio_schedule_has_relaxed_trace
    `{FloatOps} ram disk sectors sys h s inputs boundaries observations sysf hf
    admissible sail_boundaries sf memf labels :
  scalar_exact_board_mmio_trace_schedule ram disk sectors
    sys h s inputs boundaries observations sysf hf ->
  sail_macro_schedule handle admissible s (memory sys) inputs sail_boundaries sf memf ->
  sail_schedule_outcomes handle s (memory sys) inputs sail_boundaries labels ->
  sail_boundaries = boundaries /\
  sf = scalar_ram_outcome_last_state s boundaries /\
  memf = memory sysf /\
  labels = map (fun round => macro_boundary_outcome (fst round)) observations /\
  scalar_exact_board_mmio_relaxed_trace_schedule sys h observations sysf hf.
Proof.
  intros Htyped Hsail Hlabels.
  pose proof (scalar_exact_board_mmio_trace_schedule_has_sail_schedule ram disk sectors
    sys h s inputs boundaries observations sysf hf Htyped) as Hcertified.
  assert (Hequal : sail_boundaries = boundaries /\
    sf = scalar_ram_outcome_last_state s boundaries /\ memf = memory sysf)
    by (eapply sail_macro_schedule_deterministic; [exact Hsail|exact Hcertified]).
  destruct Hequal as (Hbounds & Hstate & Hmem).
  split; [exact Hbounds|]. split; [exact Hstate|]. split; [exact Hmem|].
  split.
  - rewrite Hbounds in Hlabels.
    eapply sail_schedule_outcomes_unique; [exact Hlabels|].
    exact (scalar_exact_board_mmio_trace_schedule_projects_outcomes ram disk sectors
      sys h s inputs boundaries observations sysf hf Htyped).
  - exact (scalar_exact_board_mmio_trace_schedule_has_relaxed_trace ram disk sectors
      sys h s inputs boundaries observations sysf hf Htyped).
Qed.
