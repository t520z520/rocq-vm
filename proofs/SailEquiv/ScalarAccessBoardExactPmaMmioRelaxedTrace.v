(** Relaxed executions retaining the transactions of mixed RAM and MMIO rounds. *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import CLINT Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacro SeqMacroOutcome
  DirectRelaxedBoard DirectRelaxedMacro BoardMmioTrace
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaMmioTraceReplay.

Import ListNotations.
Open Scope Z_scope.

Section MmioRelaxedTrace.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Definition scalar_exact_board_mmio_relaxed_trace_round
    sys h observation sys1 h1 : Prop :=
  (paired_steps cfg (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
    (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    h (sys_ram sys) (macro_bus_trace observation) h1 (sys_ram sys1) \/
   exists bus_final,
     paired_steps cfg (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
       (bus_route_step board (MasterHart 0)) h sys
       (macro_bus_trace observation) h1 bus_final) /\
  clos_refl_trans SysState (relaxed_sail_board_step board) sys sys1.

Lemma scalar_exact_board_source_labelled_round_has_relaxed_trace
    sys h observation sys1 h1 :
  scalar_exact_board_source_labelled_round sys h observation sys1 h1 ->
  scalar_exact_board_mmio_relaxed_trace_round sys h observation sys1 h1.
Proof.
  intros [[Hsource | (bus_final & Hsource)] Hsilent].
  - split.
    + left. eapply direct_hart_macro_reproduced_by_relaxed_steps; exact Hsource.
    + exact (sail_board_silent_schedule_in_relaxed_board board sys sys1 eq_refl Hsilent).
  - split.
    + right. exists bus_final.
      eapply direct_hart_macro_reproduced_by_relaxed_steps; exact Hsource.
    + exact (sail_board_silent_schedule_in_relaxed_board board sys sys1 eq_refl Hsilent).
Qed.

Inductive scalar_exact_board_mmio_relaxed_trace_schedule :
    SysState -> HartState -> list (HartMacroObservation * list BusTxn) ->
    SysState -> HartState -> Prop :=
| ScalarMmioRelaxedTraceDone sys h :
    scalar_exact_board_mmio_relaxed_trace_schedule sys h [] sys h
| ScalarMmioRelaxedTraceNext sys h observation sys1 h1 tail sysf hf :
    scalar_exact_board_mmio_relaxed_trace_round sys h observation sys1 h1 ->
    scalar_exact_board_mmio_relaxed_trace_schedule sys1 h1 tail sysf hf ->
    scalar_exact_board_mmio_relaxed_trace_schedule sys h
      ((observation, board_mmio_trace board (macro_bus_trace observation)) :: tail)
      sysf hf.

Theorem scalar_exact_board_mmio_trace_schedule_has_relaxed_trace
    sys h s inputs boundaries observations sysf hf :
  scalar_exact_board_mmio_trace_schedule initial_ram disk sectors
    sys h s inputs boundaries observations sysf hf ->
  scalar_exact_board_mmio_relaxed_trace_schedule sys h observations sysf hf.
Proof.
  intro Hschedule.
  pose proof (scalar_exact_board_mmio_trace_schedule_projects_source
    initial_ram disk sectors sys h s inputs boundaries observations sysf hf Hschedule)
    as Hsource.
  clear Hschedule.
  induction Hsource as [sys h | sys h observation sys1 h1 tail sysf hf Hround _ IH].
  - constructor.
  - econstructor; [exact (scalar_exact_board_source_labelled_round_has_relaxed_trace
      sys h observation sys1 h1 Hround)|exact IH].
Qed.

End MmioRelaxedTrace.
