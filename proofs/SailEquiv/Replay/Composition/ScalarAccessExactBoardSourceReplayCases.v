(** * One exact source matcher for certified boot and translated data cases *)
From Stdlib Require Import ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus MacroSchedule
  ScalarAccessBoardExactPmaIndexedReplay ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaLabelledMmioTraceReplay ScalarAccessExactBoardPmpTorReplayPhases
  ScalarAccessBoardExactPmaTranslatedClintMixedSourceReplay
  ScalarAccessBoardExactPmaTranslatedRomLowClintHighLoadFaultReplay
  ScalarAccessBoardExactPmaClintTranslatedNonstandardStoreReplay
  ScalarAccessBoardExactPmaClintTranslatedHighSigStoreReplay.

Inductive scalar_exact_board_replay_case :=
| ScalarExactBoardMemoryCsrMmio
| ScalarExactBoardTor
| ScalarExactBoardTranslatedClint
| ScalarExactBoardTranslatedRomClintLoadFault
| ScalarExactBoardTranslatedClintNonstandardStore
| ScalarExactBoardTranslatedClintSigStore.

Section BoardCases.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_replay_case_input (case : scalar_exact_board_replay_case)
    : macro_input -> ST.regstate -> SailPhysicalMemory -> Prop :=
  match case with
  | ScalarExactBoardMemoryCsrMmio =>
      scalar_exact_board_labelled_memory_csr_mmio_input initial_ram disk sectors
  | ScalarExactBoardTor =>
      scalar_exact_board_tor_replay_input initial_ram disk sectors
  | ScalarExactBoardTranslatedClint =>
      scalar_exact_board_translated_clint_mixed_input initial_ram disk sectors
  | ScalarExactBoardTranslatedRomClintLoadFault =>
      scalar_exact_board_translated_rom_low_clint_high_load_fault_input initial_ram disk sectors
  | ScalarExactBoardTranslatedClintNonstandardStore =>
      scalar_exact_board_translated_nonstandard_store_replay_input initial_ram disk sectors
  | ScalarExactBoardTranslatedClintSigStore =>
      scalar_exact_board_translated_high_sig_store_replay_input initial_ram disk sectors
  end.

Theorem scalar_exact_board_source_matcher_for_replay_cases :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (fun i s m => exists case, scalar_exact_board_replay_case_input case i s m).
Proof.
  apply scalar_exact_board_source_labelled_matcher_indexed.
  intro case. destruct case; cbn [scalar_exact_board_replay_case_input].
  - apply scalar_exact_board_source_labelled_matcher_from_mmio.
    apply scalar_exact_board_labelled_memory_csr_mmio_matcher.
  - apply scalar_exact_board_source_labelled_matcher_from_mmio.
    apply scalar_exact_board_tor_replay_matcher.
  - apply scalar_exact_board_translated_clint_mixed_matcher.
  - apply scalar_exact_board_translated_rom_low_clint_high_load_fault_source_matcher.
  - apply scalar_exact_board_translated_nonstandard_store_source_labelled_matcher.
  - apply scalar_exact_board_translated_high_sig_store_source_labelled_matcher.
Qed.
End BoardCases.
