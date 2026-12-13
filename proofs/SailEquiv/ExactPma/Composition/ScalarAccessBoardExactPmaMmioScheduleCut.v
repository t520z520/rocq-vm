(** * Split a paired execution without changing its ordered MMIO observations *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM Interface.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness
  DirectRelaxedBoard ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaSourceLabelledPrefixSafety.

Import ListNotations.

Section MmioCut.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Notation board := ScalarAccessBoardExactPmaMmioTraceReplay.board.
Local Notation handle := ScalarAccessBoardExactPmaMmioTraceReplay.handle.
Local Notation memory := ScalarAccessBoardExactPmaMmioTraceReplay.board_memory.
Local Notation replay := (scalar_exact_board_mmio_trace_schedule initial_ram disk sectors).

Theorem scalar_exact_board_mmio_trace_schedule_split sys h s
    inputs rounds observations sysf hf :
  replay sys h s inputs rounds observations sysf hf ->
  forall n,
    let '(sp, bp) := sail_prefix_endpoint n s (memory sys) rounds in
    exists sysp hp,
      bp = memory sysp /\
      replay sys h s (firstn n inputs) (firstn n rounds) (firstn n observations) sysp hp /\
      replay sysp hp sp (skipn n inputs) (skipn n rounds) (skipn n observations) sysf hf.
Proof.
  induction 1 as [sys h s | sys h s i waiting sys1 h1 s1 trace observation
    inputs rounds observations sysf hf Hrun Hround Hrest IH].
  - intros [|n]; exists sys, h; (split; [reflexivity|split; constructor]).
  - intros [|n].
    + exists sys, h. split; [reflexivity|]. split; [constructor|].
      econstructor; eassumption.
    + cbn [sail_prefix_endpoint firstn skipn]. specialize (IH n).
      destruct (sail_prefix_endpoint n s1 (memory sys1) rounds) as [sp bp].
      destruct IH as (sysp & hp & Hmemory & Hpre & Hpost).
      exists sysp, hp. split; [exact Hmemory|].
      split; [econstructor; eassumption|exact Hpost].
Qed.

Corollary scalar_exact_board_mmio_schedule_cut_labels sys h s
    inputs rounds observations sysf hf labels n :
  replay sys h s inputs rounds observations sysf hf ->
  sail_schedule_outcomes handle s (memory sys) inputs rounds labels ->
  let '(sp, bp) := sail_prefix_endpoint n s (memory sys) rounds in
  exists sysp hp,
    bp = memory sysp /\
    replay sys h s (firstn n inputs) (firstn n rounds) (firstn n observations) sysp hp /\
    replay sysp hp sp (skipn n inputs) (skipn n rounds) (skipn n observations) sysf hf /\
    firstn n labels = map (fun round => macro_boundary_outcome (fst round)) (firstn n observations) /\
    skipn n labels = map (fun round => macro_boundary_outcome (fst round)) (skipn n observations) /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sysp /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sysp sysf.
Proof.
  intros Hrun Hlabels.
  pose proof (scalar_exact_board_mmio_trace_schedule_projects_outcomes initial_ram disk sectors
    sys h s inputs rounds observations sysf hf Hrun) as Hactual.
  assert (Hsame : labels = map (fun round => macro_boundary_outcome (fst round)) observations).
  { eapply sail_schedule_outcomes_unique; eassumption. }
  subst labels.
  pose proof (scalar_exact_board_mmio_trace_schedule_split sys h s
    inputs rounds observations sysf hf Hrun n) as Hsplit.
  destruct (sail_prefix_endpoint n s (memory sys) rounds) as [sp bp].
  destruct Hsplit as (sysp & hp & Hmem & Hpre & Hpost).
  exists sysp, hp. split; [exact Hmem|]. split; [exact Hpre|]. split; [exact Hpost|].
  split; [apply firstn_map|]. split; [apply skipn_map|].
  split.
  - eapply scalar_exact_board_mmio_trace_schedule_is_relaxed. exact Hpre.
  - eapply scalar_exact_board_mmio_trace_schedule_is_relaxed. exact Hpost.
Qed.
End MmioCut.
