(** * Source-labelled dispatch for the first fragment of a split RVC FP store *)
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaSourceRvcFpFirstWordTranslationStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpFirstWordPhysicalStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpFirstClintStoreFaultSchedule
  ScalarAccessBoardExactPmaRvcClintLowStoreSourceRoute.

Definition scalar_exact_board_source_rvc_fp_first_store_route_input
    initial_ram disk sectors i s mem : Prop :=
  scalar_exact_board_source_rvc_fp_first_word_translation_store_fault_input i s mem \/
  scalar_exact_board_source_rvc_fp_first_word_physical_store_fault_input i s mem \/
  scalar_exact_board_source_rvc_fp_first_clint_store_fault_input i s mem \/
  scalar_exact_board_rvc_fp_clint_low_store_source_input i s mem.

Theorem scalar_exact_board_source_rvc_fp_first_store_route_matcher
    initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    (scalar_exact_board_source_rvc_fp_first_store_route_input initial_ram disk sectors).
Proof.
  unfold scalar_exact_board_source_rvc_fp_first_store_route_input.
  apply scalar_exact_board_source_labelled_matcher_union.
  - apply scalar_exact_board_source_rvc_fp_first_word_translation_store_fault_matcher.
  - apply scalar_exact_board_source_labelled_matcher_union.
    + apply scalar_exact_board_source_rvc_fp_first_word_physical_store_fault_matcher.
    + apply scalar_exact_board_source_labelled_matcher_union.
      * apply scalar_exact_board_source_rvc_fp_first_clint_store_fault_matcher.
      * apply scalar_exact_board_rvc_fp_clint_low_store_source_matcher.
Qed.
