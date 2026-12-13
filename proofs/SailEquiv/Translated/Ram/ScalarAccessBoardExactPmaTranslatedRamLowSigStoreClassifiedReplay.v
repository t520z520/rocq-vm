(** * Ordered source replay of translated stores with a committed RAM fragment and a rejected high SIG store *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome ScheduledOutcomeUniqueness MacroSchedule
  BoardMmioTrace DirectRelaxedBoard ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardClockSchedule ScalarAccessBoardBoundaryComposition
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessBoardExactPmaTranslatedRamLowSigStoreSourceReplay
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreDeviceFaultReplay
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreNonstandardFaultReplay
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreNativePmpFaultReplay
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreSplitPmpFaultReplay.

Section ClassifiedRamLowSigStore.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_translated_ram_low_sig_store_classified_input i s mem : Prop :=
  scalar_exact_board_translated_ram_low_sig_store_replay_input initial_ram disk sectors i s mem \/
  scalar_exact_board_translated_ram_low_sig_high_store_device_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_translated_ram_low_sig_high_store_nonstandard_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_translated_ram_low_sig_high_store_native_pmp_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_translated_ram_low_sig_high_store_split_pmp_fault_input initial_ram disk sectors i s mem.

Theorem scalar_exact_board_translated_ram_low_sig_store_classified_source_matcher :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_translated_ram_low_sig_store_classified_input).
Proof.
  unfold scalar_exact_board_translated_ram_low_sig_store_classified_input.
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_translated_ram_low_sig_store_source_labelled_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_translated_ram_low_sig_high_store_device_fault_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_translated_ram_low_sig_high_store_nonstandard_fault_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_translated_ram_low_sig_high_store_native_pmp_fault_source_matcher. }
  apply scalar_exact_board_translated_ram_low_sig_high_store_split_pmp_fault_source_matcher.
Qed.

End ClassifiedRamLowSigStore.
