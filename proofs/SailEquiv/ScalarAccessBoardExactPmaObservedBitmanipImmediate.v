(** * Combined observed replay for five concrete Zbb/Zbs immediate words. *)
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedRori5
  ScalarAccessBoardExactPmaObservedBseti5
  ScalarAccessBoardExactPmaObservedBclri5
  ScalarAccessBoardExactPmaObservedBinvi5
  ScalarAccessBoardExactPmaObservedBexti5
  ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

Definition scalar_exact_board_observed_bitmanip_immediate_input i s mem : Prop :=
  scalar_exact_board_observed_rori5_input i s mem \/
  scalar_exact_board_observed_bseti5_input i s mem \/
  scalar_exact_board_observed_bclri5_input i s mem \/
  scalar_exact_board_observed_binvi5_input i s mem \/
  scalar_exact_board_observed_bexti5_input i s mem.

Theorem scalar_exact_board_observed_bitmanip_immediate_outcome_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_bitmanip_immediate_input.
Proof.
  unfold scalar_exact_board_ram_outcome_matcher.
  intros i sys h s waiting s1 mem1 trace Hboundary Hpmm Hadmit Hrun.
  destruct Hadmit as [Hrori | [Hbseti | [Hbclri | [Hbinvi | Hbexti]]]].
  - eapply (scalar_exact_board_observed_rori5_outcome_matcher
      initial_ram disk sectors i sys h s waiting s1 mem1 trace Hboundary Hpmm Hrori Hrun).
  - eapply (scalar_exact_board_observed_bseti5_outcome_matcher
      initial_ram disk sectors i sys h s waiting s1 mem1 trace Hboundary Hpmm Hbseti Hrun).
  - eapply (scalar_exact_board_observed_bclri5_outcome_matcher
      initial_ram disk sectors i sys h s waiting s1 mem1 trace Hboundary Hpmm Hbclri Hrun).
  - eapply (scalar_exact_board_observed_binvi5_outcome_matcher
      initial_ram disk sectors i sys h s waiting s1 mem1 trace Hboundary Hpmm Hbinvi Hrun).
  - eapply (scalar_exact_board_observed_bexti5_outcome_matcher
      initial_ram disk sectors i sys h s waiting s1 mem1 trace Hboundary Hpmm Hbexti Hrun).
Qed.
