(** * Lift exact RAM outcomes to source-labelled board rounds *)
From Stdlib Require Import ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardExactPmaMixedRawDataTrapReplay.

Section RamOutcomeSourceMatcher.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Theorem scalar_exact_board_source_labelled_matcher_from_ram_outcome admissible :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors admissible ->
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors admissible.
Proof.
  intros Hmatch i sys h s waiting sf memf trace [Hboundary Hpmm] Hadmit Hrun.
  destruct (Hmatch i sys h s waiting sf memf trace Hboundary Hpmm Hadmit Hrun)
    as (sys' & h' & obs & Hmem & Hround).
  destruct Hround as [Hsource Hobs Hclock Hnext Hcontrols].
  exists sys', h', obs. split; [exact Hmem|].
  split.
  - split; [exact Hnext|].
    exact (scalar_board_machine_pmm_disabled_of_controls s sf Hcontrols Hpmm).
  - destruct Hclock as [[Hsilent _ _] _].
    split; [split; [now left|exact Hsilent]|exact Hobs].
Qed.
End RamOutcomeSourceMatcher.
