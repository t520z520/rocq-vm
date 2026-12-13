(** * Preserve the source transaction list of a matched RAM or timer round *)
From Stdlib Require Import ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaTimerOutcome
  ScalarAccessBoardExactPmaDataOutcomeSchedule ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay.

Section DataSourceMatcher.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Theorem scalar_exact_board_source_labelled_matcher_from_data covered :
  scalar_exact_board_data_outcome_matcher initial_ram disk sectors covered ->
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors covered.
Proof.
  intros Hmatch i sys h s waiting final final_mem trace Hboundary Hadmit Hrun.
  destruct (Hmatch i sys h s waiting final final_mem trace Hboundary Hadmit Hrun)
    as (sys' & h' & obs & device & Hmem & Hnext & Hround).
  exists sys', h', obs. split; [exact Hmem|]. split; [exact Hnext|].
  destruct Hround as [obs [Hsource Hlabel Hclock _ _] |
    data obs txn [Hsource _ _ _ Hlabel Hclock _] | obs Hsource Hlabel Hclock].
  all: destruct Hclock as [[Hschedule _ _] _]; split; [|exact Hlabel].
  - exact (conj (or_introl Hsource) Hschedule).
  - split; [right; now exists data|exact Hschedule].
  - exact (conj (or_introl Hsource) Hschedule).
Qed.
End DataSourceMatcher.
