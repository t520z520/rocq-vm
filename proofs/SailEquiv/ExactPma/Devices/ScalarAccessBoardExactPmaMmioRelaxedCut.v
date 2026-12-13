(** Split a certified mixed RAM/MMIO execution at a shared exact boundary. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SeqMacroOutcome
  ScheduledOutcomeUniqueness ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaSourceLabelledPrefixSafety
  ScalarAccessBoardExactPmaMmioScheduleCut ScalarAccessBoardExactPmaMmioRelaxedTrace.

Section RelaxedCut.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Notation handle := ScalarAccessBoardExactPmaMmioTraceReplay.handle.
Local Notation memory := ScalarAccessBoardExactPmaMmioTraceReplay.board_memory.
Local Notation replay := (scalar_exact_board_mmio_trace_schedule initial_ram disk sectors).
Local Notation labels := (map (fun round => macro_boundary_outcome (fst round))).

Theorem scalar_exact_board_mmio_relaxed_cut sys h s inputs rounds observations sysf hf n :
  replay sys h s inputs rounds observations sysf hf ->
  let '(sp, bp) := sail_prefix_endpoint n s (memory sys) rounds in
  exists sysp hp,
    bp = memory sysp /\
    replay sys h s (firstn n inputs) (firstn n rounds) (firstn n observations) sysp hp /\
    replay sysp hp sp (skipn n inputs) (skipn n rounds) (skipn n observations) sysf hf /\
    sail_schedule_outcomes handle s (memory sys) (firstn n inputs) (firstn n rounds)
      (labels (firstn n observations)) /\
    sail_schedule_outcomes handle sp bp (skipn n inputs) (skipn n rounds)
      (labels (skipn n observations)) /\
    scalar_exact_board_mmio_relaxed_trace_schedule sys h (firstn n observations) sysp hp /\
    scalar_exact_board_mmio_relaxed_trace_schedule sysp hp (skipn n observations) sysf hf.
Proof.
  intro Hreplay.
  pose proof (scalar_exact_board_mmio_trace_schedule_split initial_ram disk sectors
    sys h s inputs rounds observations sysf hf Hreplay n) as Hcut.
  destruct (sail_prefix_endpoint n s (memory sys) rounds) as [sp bp].
  destruct Hcut as (sysp & hp & Hmemory & Hpre & Hpost).
  exists sysp, hp. split; [exact Hmemory|].
  split; [exact Hpre|]. split; [exact Hpost|].
  split.
  - eapply scalar_exact_board_mmio_trace_schedule_projects_outcomes. exact Hpre.
  - split.
    + rewrite Hmemory.
      eapply scalar_exact_board_mmio_trace_schedule_projects_outcomes. exact Hpost.
    + split.
      * eapply scalar_exact_board_mmio_trace_schedule_has_relaxed_trace. exact Hpre.
      * eapply scalar_exact_board_mmio_trace_schedule_has_relaxed_trace. exact Hpost.
Qed.

End RelaxedCut.
