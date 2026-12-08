(** * Recover ordered source observations from a clock-aligned replay *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SeqMacroOutcome BoardMmioTrace
  MacroScheduleTwoWayReplay DirectRelaxedBoard
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaSourceLabelledRelaxed
  ScalarAccessBoardExactPmaClockedSourceSchedule.

Import ListNotations.
Open Scope Z_scope.

Section ClockedObservations.
Context `{FloatOps}.
Local Definition board := sail_rva20s64_board_config 0x80000000.

Theorem scalar_exact_board_clocked_outcomes_project_observations initial inputs labels final :
  source_outcome_schedule scalar_exact_board_clocked_source_step initial inputs labels final ->
  exists observations,
    scalar_exact_board_source_labelled_schedule (fst initial) (snd initial) observations
      (fst final) (snd final) /\
    labels = map (fun round => macro_boundary_outcome (fst round)) observations /\
    clos_refl_trans SysState (relaxed_sail_board_step board) (fst initial) (fst final).
Proof.
  intro Hrun.
  induction Hrun as [state | state i label middle inputs labels final Hstep Htail IH].
  - exists []. split; [constructor|]. split; [reflexivity|apply rt_refl].
  - destruct Hstep as (_ & observation & Hlabel & Hsource).
    destruct IH as (tail & Hobservations & Hlabels & _).
    exists ((observation, board_mmio_trace board (macro_bus_trace observation)) :: tail).
    assert (Hsource_replay : scalar_exact_board_source_labelled_schedule
      (fst state) (snd state)
      ((observation, board_mmio_trace board (macro_bus_trace observation)) :: tail)
      (fst final) (snd final)).
    { econstructor; [exact Hsource|exact Hobservations]. }
    split; [exact Hsource_replay|]. split.
    + simpl. now rewrite Hlabel, Hlabels.
    + now apply scalar_exact_board_source_labelled_schedule_in_relaxed_board in Hsource_replay.
Qed.
End ClockedObservations.
