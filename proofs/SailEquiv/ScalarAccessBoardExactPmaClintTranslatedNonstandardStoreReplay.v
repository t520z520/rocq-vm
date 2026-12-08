(** * Source-labelled replay for nonnative low CLINT store faults *)
From Stdlib Require Import ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreRangeNonstandardObserved
  ScalarAccessBoardExactPmaCompressedClintTranslatedFirstStoreRangeNonstandardObserved.

Section TranslatedNonstandardStoreReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_translated_nonstandard_store_replay_input i s mem : Prop :=
  scalar_exact_board_observed_clint_translated_first_store_range_nonstandard_fault_input
    initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_clint_translated_first_store_range_nonstandard_fault_input
    initial_ram disk sectors i s mem.

Theorem scalar_exact_board_translated_nonstandard_store_source_labelled_matcher :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    scalar_exact_board_translated_nonstandard_store_replay_input.
Proof.
  unfold scalar_exact_board_translated_nonstandard_store_replay_input.
  apply scalar_exact_board_source_labelled_matcher_union.
  - apply scalar_exact_board_source_labelled_matcher_from_mmio.
    exact (scalar_exact_board_observed_clint_translated_first_store_range_nonstandard_fault_mmio_matcher
      initial_ram disk sectors).
  - apply scalar_exact_board_source_labelled_matcher_from_mmio.
    exact (scalar_exact_board_observed_compressed_clint_translated_first_store_range_nonstandard_fault_mmio_matcher
      initial_ram disk sectors).
Qed.

End TranslatedNonstandardStoreReplay.
