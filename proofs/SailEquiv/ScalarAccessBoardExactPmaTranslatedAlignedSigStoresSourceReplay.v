(** * Ordered source replay for translated aligned SIG stores *)
From Stdlib Require Import ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreSourceReplay
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreFaultSourceReplay
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreSourceReplay.

Section TranslatedAlignedSigStoresReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_translated_aligned_sig_stores_input i s mem : Prop :=
  scalar_exact_board_translated_aligned_sig_store_replay_input initial_ram disk sectors i s mem \/
  scalar_exact_board_translated_aligned_sig_store_fault_replay_input initial_ram disk sectors i s mem \/
  scalar_exact_board_translated_aligned_sig_platform_store_replay_input initial_ram disk sectors i s mem.

Theorem scalar_exact_board_translated_aligned_sig_stores_source_matcher :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    scalar_exact_board_translated_aligned_sig_stores_input.
Proof.
  unfold scalar_exact_board_translated_aligned_sig_stores_input.
  apply scalar_exact_board_source_labelled_matcher_union.
  - apply scalar_exact_board_translated_aligned_sig_store_source_labelled_matcher.
  - apply scalar_exact_board_source_labelled_matcher_union.
    + apply scalar_exact_board_translated_aligned_sig_store_fault_source_labelled_matcher.
    + apply scalar_exact_board_translated_aligned_sig_platform_store_source_labelled_matcher.
Qed.

End TranslatedAlignedSigStoresReplay.
