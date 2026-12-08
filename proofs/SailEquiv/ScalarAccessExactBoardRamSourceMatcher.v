(** * Use checked RAM rounds in the exact labelled source matcher *)
From Stdlib Require Import ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay.

Section RamSourceMatcher.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Theorem scalar_exact_board_source_labelled_matcher_from_ram covered :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors covered ->
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors covered.
Proof.
  intros Hmatch i sys h s waiting sf mf trace [Hboundary Hpmm] Hadmit Hrun.
  destruct (Hmatch i sys h s waiting sf mf trace Hboundary Hpmm Hadmit Hrun)
    as (sysf & hf & obs & Hmem & [Hsource Hobserved Hclock Hfinal Hcontrols]).
  destruct Hclock as [[Hsteps _ _] _].
  exists sysf, hf, obs. split; [exact Hmem|].
  split.
  - exact (conj Hfinal (scalar_board_machine_pmm_disabled_of_controls s sf Hcontrols Hpmm)).
  - exact (conj (conj (or_introl Hsource) Hsteps) Hobserved).
Qed.
End RamSourceMatcher.
