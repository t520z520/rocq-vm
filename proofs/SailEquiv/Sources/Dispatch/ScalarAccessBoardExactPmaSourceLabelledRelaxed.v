(** * Transfer a checked source-labelled board schedule to the relaxed board *)
From Stdlib Require Import ZArith Relations.Relation_Operators.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import DirectRelaxedBoard
  ScalarAccessBoardExactPmaSourceLabelledProjection.

Theorem scalar_exact_board_source_labelled_schedule_is_silent `{FloatOps}
    sys h observations sysf hf :
  scalar_exact_board_source_labelled_schedule sys h observations sysf hf ->
  clos_refl_trans SysState
    (fun before after => sys_step (sail_rva20s64_board_config 0x80000000%Z) before EvSilent after)
    sys sysf.
Proof.
  induction 1 as [sys h | sys h observation sys' h' tail sysf hf Hround Htail IH].
  - apply rt_refl.
  - eapply rt_trans; [exact (proj2 Hround)|exact IH].
Qed.

Corollary scalar_exact_board_source_labelled_schedule_in_relaxed_board `{FloatOps}
    sys h observations sysf hf :
  scalar_exact_board_source_labelled_schedule sys h observations sysf hf ->
  clos_refl_trans SysState (relaxed_sail_board_step (sail_rva20s64_board_config 0x80000000%Z))
    sys sysf.
Proof.
  intro Hsource. apply sail_board_silent_schedule_in_relaxed_board; [reflexivity|].
  exact (scalar_exact_board_source_labelled_schedule_is_silent _ _ _ _ _ Hsource).
Qed.
