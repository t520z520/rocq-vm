(** * Ordered source replay of translated aligned SIG platform stores rejected for reserved bits *)
From Stdlib Require Import ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreReservedObserved
  ScalarAccessBoardExactPmaCompressedTranslatedAlignedSigPlatformStoreReservedObserved.

Section TranslatedAlignedSigPlatformStoreReservedReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_translated_aligned_sig_platform_store_reserved_replay_input i s mem : Prop :=
  scalar_exact_board_observed_translated_aligned_sig_platform_store_reserved_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_translated_aligned_sig_platform_store_reserved_input initial_ram disk sectors i s mem.

Theorem scalar_exact_board_translated_aligned_sig_platform_store_reserved_source_labelled_matcher :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    scalar_exact_board_translated_aligned_sig_platform_store_reserved_replay_input.
Proof.
  unfold scalar_exact_board_translated_aligned_sig_platform_store_reserved_replay_input.
  apply scalar_exact_board_source_labelled_matcher_union.
  - apply scalar_exact_board_source_labelled_matcher_from_mmio.
    exact (scalar_exact_board_observed_translated_aligned_sig_platform_store_reserved_mmio_matcher initial_ram disk sectors).
  - apply scalar_exact_board_source_labelled_matcher_from_mmio.
    exact (scalar_exact_board_observed_compressed_translated_aligned_sig_platform_store_reserved_mmio_matcher initial_ram disk sectors).
Qed.

End TranslatedAlignedSigPlatformStoreReservedReplay.
