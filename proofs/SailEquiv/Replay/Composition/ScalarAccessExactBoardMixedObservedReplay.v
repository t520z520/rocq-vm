(** Replay the combined observed exact-board profile from cold reset. *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM Interface.
From RocqVM.ISA Require Import Decode FloatOps Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus
  SailScalarPhysicalBus MacroSchedule ScheduledOutcomeUniqueness DirectRelaxedBoard ScalarAccessPointerMask
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaMmioRelaxedTrace
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule SeqMacroOutcome
  ScalarAccessBoardExactPmaSourceLabelledPrefixSafety
  ScalarAccessBoardExactPmaRelaxedPrefixSafety ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaCertifiedMatcherReplay
  ScalarAccessExactBoardSpecialControlMmioReplay
  ScalarAccessExactBoardMemoryAtomicTrapMmioReplay
  ScalarAccessBoardExactPmaFpMmioReplay ScalarAccessBoardExactPmaIllegalBaseFromFetch
  ScalarAccessBoardExactPmaObservedFpBinary ScalarAccessBoardExactPmaObservedFpMinMax
  ScalarAccessBoardExactPmaObservedFpSqrt ScalarAccessBoardExactPmaObservedFpFma
  ScalarAccessBoardExactPmaObservedFpPrecision
  ScalarAccessBoardExactPmaObservedFpToInt ScalarAccessBoardExactPmaObservedFpFromInt
  ScalarAccessBoardExactPmaObservedSfenceAll ScalarAccessBoardExactPmaObservedSfence
  ScalarAccessBoardExactPmaObservedDeniedSfence ScalarAccessBoardExactPmaObservedAsynchronousOutcome
  ScalarAccessBoardExactPmaObservedBitmanip ScalarAccessBoardExactPmaObservedBitmanipImmediate
  ScalarAccessBoardExactPmaRvcAluSchedule ScalarAccessBoardExactPmaCAddiSchedule
  ScalarAccessBoardExactPmaObservedFpAlignedLoadSchedule
  ScalarAccessBoardExactPmaObservedFpMisalignedLoadSchedule
  ScalarAccessBoardExactPmaObservedFpSplitLoadSchedule
  ScalarAccessBoardExactPmaObservedFpAlignedLoadTranslationTrapSchedule
  ScalarAccessBoardExactPmaObservedFpSplitLoadLowTranslationTrapSchedule
  ScalarAccessBoardExactPmaObservedRvcFpLoadFirstTranslationTrapMatcher
  ScalarAccessBoardExactPmaObservedRvcFpSplitLoadHighTranslationTrapMatcher
  ScalarAccessBoardExactPmaObservedRvcFpSplitLoadHighPhysicalTrapMatcher
  ScalarAccessBoardExactPmaObservedRvcFpSplitLoadLowPhysicalTrapMatcher
  ScalarAccessBoardExactPmaObservedRvcFpSingletonLoadPhysicalTrapMatcher
  ScalarAccessBoardExactPmaObservedRvcFpAlignedLoadPmaTrapMatcher
  ScalarAccessBoardExactPmaObservedRvcFpAlignedLoadPmpTrapMatcher
  ScalarAccessBoardExactPmaObservedRvcFpBareAlignedLoadPhysicalTrapMatcher
  ScalarAccessBoardExactPmaObservedRvcFpBareMisalignedLoadPhysicalTrapMatcher
  ScalarAccessBoardExactPmaObservedFpClintHighTranslationTrapSchedule
  ScalarAccessBoardExactPmaObservedRvcFpClintHighTranslationTrapSchedule
  ScalarAccessBoardExactPmaObservedRvcFpTranslatedAlignedClintLoadFaultSchedule
  ScalarAccessBoardExactPmaObservedRvcFpBareAlignedClintLoadFaultSchedule
  ScalarAccessBoardExactPmaObservedRvcFpTranslatedClintStoreSchedule
  ScalarAccessBoardExactPmaObservedRvcFpSplitStoreHighTranslationTrapSchedule
  ScalarAccessBoardExactPmaObservedRvcFpTranslatedAlignedStorePhysicalTrapSchedule
  ScalarAccessBoardExactPmaObservedRvcFpBareAlignedStorePhysicalTrapSchedule
  ScalarAccessBoardExactPmaObservedRvcFpSplitStoreHighPhysicalTrapSchedule
  ScalarAccessBoardExactPmaObservedRvcFpSingletonStorePhysicalTrapSchedule
  ScalarAccessBoardExactPmaObservedRvcFpSplitStoreLowPhysicalTrap
  ScalarAccessBoardExactPmaObservedFpSplitLoadHighTranslationTrapSchedule
  ScalarAccessBoardExactPmaObservedFpSplitLoadHighPmpTrapSchedule
  ScalarAccessBoardExactPmaObservedFpSplitLoadHighPmaTrapSchedule
  ScalarAccessBoardExactPmaObservedFpSplitLoadLowPhysicalTrapSchedule
  ScalarAccessBoardExactPmaObservedFpSingletonLoadTranslationTrapSchedule
  ScalarAccessBoardExactPmaObservedFpSingletonLoadPhysicalTrapSchedule
  ScalarAccessBoardExactPmaObservedFpBareMisalignedLoadPhysicalTrapSchedule
  ScalarAccessBoardExactPmaObservedFpBareAlignedLoadPhysicalTrapSchedule
  ScalarAccessBoardExactPmaObservedFpAlignedStoreSchedule
  ScalarAccessBoardExactPmaObservedSingleRangeRvcFpStoreSchedule
  ScalarAccessBoardExactPmaObservedSplitRvcFpStoreSchedule
  ScalarAccessBoardExactPmaObservedFpMisalignedStoreSchedule
  ScalarAccessBoardExactPmaObservedFpMisalignedStoreFirstPhysicalTrapSchedule
  ScalarAccessBoardExactPmaObservedFpStoreFirstTranslationTrapSchedule
  ScalarAccessBoardExactPmaObservedRvcFpStoreFirstTranslationTrapMatcher
  ScalarAccessBoardExactPmaObservedFpTranslatedAlignedStorePhysicalTrapSchedule
  ScalarAccessBoardExactPmaObservedFpBareAlignedStorePhysicalTrapSchedule
  ScalarAccessBoardExactPmaObservedFpSplitStoreSchedule
  ScalarAccessBoardExactPmaObservedFpSplitStoreHighTranslationTrapSchedule
  ScalarAccessBoardExactPmaObservedFpSplitStoreHighPhysicalTrapSchedule
  ScalarAccessBoardExactPmaObservedFpMemoryDisabled
  ScalarAccessBoardExactPmaObservedRvcFpMemoryDisabled
  ScalarAccessBoardExactPmaObservedFpNarrowMemoryIllegal
  ScalarAccessBoardExactPmaLabelledBoardReplay ScalarAccessBoardExactPmaLabelledMmioTraceReplay
  ScalarAccessBoardExactPmaCompressedMemorySchedule
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformLoadReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaObservedFpTranslatedSigVersionStoreSchedule
  ScalarAccessBoardExactPmaObservedFpTranslatedSigPlatformStoreSchedule
  ScalarAccessBoardExactPmaObservedFpBareSigStoreSchedule
  ScalarAccessBoardExactPmaObservedFpTranslatedSigVersionLoadSchedule
  ScalarAccessBoardExactPmaObservedFpTranslatedClintLoadSchedule
  ScalarAccessBoardExactPmaObservedFpTranslatedBootRomLoadSchedule
  ScalarAccessBoardExactPmaObservedFpTranslatedTwoMemoryLoadSchedule
  ScalarAccessBoardExactPmaObservedRamClintFldSchedule
  ScalarAccessBoardExactPmaObservedRamClintFldFaultSchedule
  ScalarAccessBoardExactPmaObservedClintBootRomFldSchedule
  ScalarAccessBoardExactPmaObservedBootRomClintFldSchedule
  ScalarAccessBoardExactPmaObservedBootRomClintFldFaultSchedule
  ScalarAccessBoardExactPmaObservedClintSigFldSchedule
  ScalarAccessBoardExactPmaObservedFpTranslatedClintLoadFaultSchedule
  ScalarAccessBoardExactPmaObservedFpTranslatedSigLoadDeviceFaultSchedule
  ScalarAccessBoardExactPmaObservedFpTranslatedAlignedLoadPmaFaultSchedule
  ScalarAccessBoardExactPmaObservedFpTranslatedAlignedLoadPmpFaultSchedule
  ScalarAccessBoardExactPmaObservedClintRamFldSchedule
  ScalarAccessBoardExactPmaObservedClintClintFldSchedule
  ScalarAccessBoardExactPmaObservedFpTranslatedSigLoadPmpFaultSchedule
  ScalarAccessBoardExactPmaObservedFpTranslatedSigPlatformSplitLoadDeviceFaultSchedule
  ScalarAccessBoardExactPmaObservedFpTranslatedSigPlatformSplitLoadPmpFaultSchedule
  ScalarAccessBoardExactPmaBaseAluSchedule.

Open Scope Z_scope.
#[local] Existing Instance SailFloatOps.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedBareMmioFpLoadDeviceFaultSchedule.

Definition scalar_exact_board_mixed_observed_input
    (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z) i s mem : Prop :=
  scalar_exact_board_labelled_memory_csr_mmio_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_sfence_all_input i s mem \/
  scalar_exact_board_observed_sfence_selected_input i s mem \/
  scalar_exact_board_observed_denied_sfence_input i s mem \/
  scalar_exact_board_observed_asynchronous_outcome_input i s mem \/
  scalar_exact_board_observed_bitmanip_input i s mem \/
  scalar_exact_board_observed_bitmanip_immediate_input i s mem \/
  scalar_exact_board_observed_rvc_alu_input i s mem \/
  scalar_exact_board_observed_c_addi_input i s mem \/
  scalar_exact_board_observed_base_alu_input i s mem \/
  scalar_exact_board_observed_fp_aligned_load_input i s mem \/
  scalar_exact_board_observed_fp_misaligned_load_input i s mem \/
  scalar_exact_board_observed_fp_split_load_input i s mem \/
  scalar_exact_board_observed_fp_aligned_load_translation_trap_input i s mem \/
  scalar_exact_board_observed_fp_split_load_low_translation_trap_input i s mem \/
  scalar_exact_board_observed_rvc_fp_load_first_translation_trap_input i s mem \/
  scalar_exact_board_observed_rvc_fp_split_load_high_translation_trap_input i s mem \/
  scalar_exact_board_observed_rvc_fp_split_load_high_physical_trap_input i s mem \/
  scalar_exact_board_observed_rvc_fp_split_load_low_physical_trap_input i s mem \/
  scalar_exact_board_observed_rvc_fp_singleton_load_physical_trap_input i s mem \/
  scalar_exact_board_observed_rvc_fp_aligned_load_pma_trap_input i s mem \/
  scalar_exact_board_observed_rvc_fp_aligned_load_pmp_trap_input i s mem \/
  scalar_exact_board_observed_rvc_fp_bare_aligned_load_physical_trap_input i s mem \/
  scalar_exact_board_observed_rvc_fp_bare_misaligned_load_physical_trap_input i s mem \/
  scalar_exact_board_observed_fp_split_load_high_translation_trap_input i s mem \/
  scalar_exact_board_observed_fp_split_load_high_pmp_trap_input i s mem \/
  scalar_exact_board_observed_fp_split_load_high_pma_trap_input i s mem \/
  scalar_exact_board_observed_fp_split_load_low_physical_trap_input i s mem \/
  scalar_exact_board_observed_fp_singleton_load_translation_trap_input i s mem \/
  scalar_exact_board_observed_fp_singleton_load_physical_trap_input i s mem \/
  scalar_exact_board_observed_fp_bare_misaligned_load_physical_trap_input i s mem \/
  scalar_exact_board_observed_fp_bare_aligned_load_physical_trap_input i s mem \/
  scalar_exact_board_observed_fp_aligned_store_input i s mem \/
  scalar_exact_board_observed_single_range_fsdsp_input i s mem \/
  scalar_exact_board_observed_single_range_fsd_input i s mem \/
  scalar_exact_board_observed_split_compressed_fp_store_input i s mem \/
  scalar_exact_board_observed_fp_misaligned_store_input i s mem \/
  scalar_exact_board_observed_fp_misaligned_store_first_physical_trap_input i s mem \/
  scalar_exact_board_observed_rvc_fp_singleton_store_physical_trap_input i s mem \/
  scalar_exact_board_observed_rvc_fp_split_store_low_physical_trap_input i s mem \/
  scalar_exact_board_observed_fp_store_first_translation_trap_input i s mem \/
  scalar_exact_board_observed_rvc_fp_store_first_translation_trap_input i s mem \/
  scalar_exact_board_observed_fp_translated_aligned_store_physical_trap_input i s mem \/
  scalar_exact_board_observed_rvc_fp_translated_aligned_store_physical_trap_input i s mem \/
  scalar_exact_board_observed_fp_bare_aligned_store_physical_trap_input i s mem \/
  scalar_exact_board_observed_rvc_fp_bare_aligned_store_physical_trap_input i s mem \/
  scalar_exact_board_observed_fp_split_store_input i s mem \/
  scalar_exact_board_observed_fp_split_store_high_translation_trap_input i s mem \/
  scalar_exact_board_observed_rvc_fp_split_store_high_translation_trap_input i s mem \/
  scalar_exact_board_observed_fp_split_store_high_physical_trap_input i s mem \/
  scalar_exact_board_observed_rvc_fp_split_store_high_physical_trap_input i s mem \/
  scalar_exact_board_observed_fp_memory_disabled_input i s mem \/
  scalar_exact_board_observed_rvc_fp_memory_disabled_input i s mem \/
  scalar_exact_board_observed_fp_narrow_memory_illegal_input i s mem \/
  scalar_exact_board_observed_fp_to_int_input i s mem \/
  scalar_exact_board_observed_fp_from_int_input i s mem \/
  (exists word, decode32 word = None /\
    Sail.ext_decode word = ST.returnM (ST.ILLEGAL word) /\
    scalar_exact_board_illegal_base_fetch_input word i s mem) \/
  scalar_exact_board_labelled_active_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_ram_and_compressed_memory_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_fp_binary_input i s mem \/
  scalar_exact_board_observed_fp_minmax_input i s mem \/
  scalar_exact_board_observed_fp_sqrt_input i s mem \/
  scalar_exact_board_observed_fp_fma_input i s mem \/
  scalar_exact_board_observed_fp_precision_input i s mem \/
  scalar_exact_board_observed_translated_aligned_clint_fp_load_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_translated_aligned_sig_fp_load_device_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_bare_aligned_mmio_fp_load_device_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_translated_aligned_fp_load_pma_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_translated_aligned_fp_load_pmp_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_translated_sig_fp_load_pmp_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_translated_sig_platform_split_fp_load_device_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_translated_sig_platform_split_fp_load_pmp_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_translated_ram_clint_fld_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_translated_boot_rom_clint_fld_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_fp_or_mmio_input
    (@scalar_exact_board_memory_atomic_trap_mmio_input SailFloatOps initial_ram disk sectors)
    i s mem.

Theorem scalar_exact_board_mixed_observed_matcher
    (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z) :
  @scalar_exact_board_mmio_trace_matcher SailFloatOps initial_ram disk sectors
    (scalar_exact_board_mixed_observed_input initial_ram disk sectors).
Proof.
  unfold scalar_exact_board_mixed_observed_input.
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_labelled_memory_csr_mmio_matcher|].
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_sfence_all_ram_outcome_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_sfence_selected_ram_outcome_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_denied_sfence_ram_outcome_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_asynchronous_outcome_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_bitmanip_outcome_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply (@scalar_exact_board_observed_bitmanip_immediate_outcome_matcher SailFloatOps). }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_rvc_alu_outcome_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_c_addi_outcome_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_base_alu_outcome_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_aligned_load_outcome_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_misaligned_load_outcome_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_split_load_outcome_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_aligned_load_translation_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_split_load_low_translation_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_rvc_fp_load_first_translation_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_rvc_fp_split_load_high_translation_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_rvc_fp_split_load_high_physical_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_rvc_fp_split_load_low_physical_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_rvc_fp_singleton_load_physical_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_rvc_fp_aligned_load_pma_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_rvc_fp_aligned_load_pmp_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_rvc_fp_bare_aligned_load_physical_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_rvc_fp_bare_misaligned_load_physical_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_split_load_high_translation_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_split_load_high_pmp_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_split_load_high_pma_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_split_load_low_physical_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_singleton_load_translation_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_singleton_load_physical_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_bare_misaligned_load_physical_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_bare_aligned_load_physical_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_aligned_store_outcome_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_single_range_fsdsp_outcome_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_single_range_fsd_outcome_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_split_compressed_fp_store_outcome_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_misaligned_store_outcome_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_misaligned_store_first_physical_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_rvc_fp_singleton_store_physical_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_rvc_fp_split_store_low_physical_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_store_first_translation_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_rvc_fp_store_first_translation_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_translated_aligned_store_physical_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_rvc_fp_translated_aligned_store_physical_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_bare_aligned_store_physical_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_rvc_fp_bare_aligned_store_physical_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_split_store_outcome_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_split_store_high_translation_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_rvc_fp_split_store_high_translation_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_split_store_high_physical_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_rvc_fp_split_store_high_physical_trap_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply (@scalar_exact_board_observed_fp_memory_disabled_outcome_matcher SailFloatOps). }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply (@scalar_exact_board_observed_rvc_fp_memory_disabled_matcher SailFloatOps). }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply (@scalar_exact_board_observed_fp_narrow_memory_illegal_outcome_matcher SailFloatOps). }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_to_int_outcome_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_from_int_outcome_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { intros i sys h s waiting final final_mem trace Hinvariant Hpmm
      (word & Hdecode & Hsail & Hfetch) Hrun.
    eapply (scalar_exact_board_illegal_base_fetch_ram_outcome_matcher
      initial_ram disk sectors word Hdecode Hsail); eassumption. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_labelled_active_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_ram_and_compressed_memory_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_binary_outcome_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_minmax_outcome_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_sqrt_outcome_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_fma_outcome_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome|].
  { apply scalar_exact_board_observed_fp_precision_outcome_matcher. }
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_observed_translated_aligned_clint_fp_load_fault_mmio_matcher|].
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_observed_translated_aligned_sig_fp_load_device_fault_mmio_matcher|].
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_observed_bare_aligned_mmio_fp_load_device_fault_mmio_matcher|].
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_observed_translated_aligned_fp_load_pma_fault_mmio_matcher|].
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_observed_translated_aligned_fp_load_pmp_fault_mmio_matcher|].
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_observed_translated_sig_fp_load_pmp_fault_mmio_matcher|].
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_observed_translated_sig_platform_split_fp_load_device_fault_mmio_matcher|].
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_observed_translated_sig_platform_split_fp_load_pmp_fault_mmio_matcher|].
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_observed_translated_ram_clint_fld_fault_mmio_matcher|].
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_observed_translated_boot_rom_clint_fld_fault_mmio_matcher|].
  apply scalar_exact_board_fp_memory_atomic_trap_mmio_matcher.
Qed.

Corollary scalar_exact_board_replay_mixed_observed_from_reset
    (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z)
    inputs boundaries sf memf :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  sail_macro_schedule (sail_scalar_physical_effects board)
    (scalar_exact_board_mixed_observed_input initial_ram disk sectors)
    s0 (memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_mmio_trace_schedule initial_ram disk sectors sys0
      h0 s0 inputs boundaries observations sysf hf /\
    sail_schedule_outcomes (sail_scalar_physical_effects board) s0 (memory sys0)
      inputs boundaries (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    scalar_exact_board_mmio_relaxed_trace_schedule sys0 h0 observations sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    (scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sysf hf sf /\
      scalar_pmm_disabled sf PrivM) /\
    memf = memory sysf.
Proof.
  intros board sys0 h0 s0 memory Hschedule.
  destruct (scalar_exact_board_replay_mmio_trace_schedule_from_reset_with_matcher
    initial_ram disk sectors (scalar_exact_board_mixed_observed_input initial_ram disk sectors)
    inputs boundaries sf memf (scalar_exact_board_mixed_observed_matcher initial_ram disk sectors) Hschedule)
    as (sysf & hf & observations & Htrace & Hboard & Hboundary & Hmemory).
  exists sysf, hf, observations. split; [exact Htrace|].
  split.
  - exact (scalar_exact_board_mmio_trace_schedule_projects_outcomes initial_ram disk sectors
      sys0 h0 s0 inputs boundaries observations sysf hf Htrace).
  - split; [|exact (conj Hboard (conj Hboundary Hmemory))].
    exact (scalar_exact_board_mmio_trace_schedule_has_relaxed_trace initial_ram disk sectors
      sys0 h0 s0 inputs boundaries observations sysf hf Htrace).
Qed.

Corollary scalar_exact_board_mixed_observed_relaxed_safety_at_all_prefixes
    (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z)
    (safe : ST.regstate -> SailPhysicalMemory -> list (HartMacroObservation * list BusTxn) -> Prop) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let reset := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let regs := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  (forall sys h s observations,
    clos_refl_trans SysState (relaxed_sail_board_step board) reset sys ->
    scalar_exact_board_mmio_relaxed_trace_schedule reset scalar_board_reset_hart observations sys h ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    safe s (memory sys) observations) ->
  forall inputs rounds final mem,
    sail_macro_schedule (sail_scalar_physical_effects board)
      (scalar_exact_board_mixed_observed_input initial_ram disk sectors)
      regs (memory reset) inputs rounds final mem ->
    exists observations,
      sail_schedule_outcomes (sail_scalar_physical_effects board) regs (memory reset)
        inputs rounds (map (fun round => macro_boundary_outcome (fst round)) observations) /\
      forall n,
        let '(sp, bp) := sail_prefix_endpoint n regs (memory reset) rounds in
        safe sp bp (firstn n observations).
Proof.
  intros board reset regs memory Hsafe inputs rounds final mem Hschedule.
  destruct (scalar_exact_board_replay_mixed_observed_from_reset
    initial_ram disk sectors inputs rounds final mem Hschedule)
    as (sysf & hf & rounds_trace & _ & Hlabels & _).
  destruct (scalar_exact_board_mmio_relaxed_safety_at_all_prefixes initial_ram disk sectors
    (scalar_exact_board_mixed_observed_input initial_ram disk sectors) safe
    (scalar_exact_board_mixed_observed_matcher initial_ram disk sectors)
    Hsafe inputs rounds final mem _ Hschedule Hlabels)
    as (observations & Heq & Hprefixes).
  exists observations. split; [now rewrite <- Heq|exact Hprefixes].
Qed.

Corollary scalar_exact_board_replay_mixed_observed_with_sig_platform_loads_from_reset
    (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z)
    inputs boundaries sf memf :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  sail_macro_schedule (sail_scalar_physical_effects board)
    (fun i s m => scalar_pmp_slot16_not_tor_locked s ->
      (scalar_exact_board_mixed_observed_input initial_ram disk sectors i s m \/
       scalar_exact_board_translated_aligned_sig_platform_load_input initial_ram disk sectors i s m) /\
      scalar_pmp_slot16_round_safe 0x80000000 i s m)
    s0 (memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_source_labelled_schedule sys0 h0 observations sysf hf /\
    sail_schedule_outcomes (sail_scalar_physical_effects board) s0 (memory sys0) inputs boundaries
      (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sysf hf sf /\
    memf = memory sysf /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) boundaries /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros board sys0 h0 s0 memory Hschedule.
  eapply scalar_exact_board_replay_translated_aligned_sig_platform_load_from_reset; [|exact Hschedule].
  apply scalar_exact_board_source_labelled_matcher_from_mmio.
  apply scalar_exact_board_mixed_observed_matcher.
Qed.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaObservedFpTranslatedSigVersionWidthFaultSchedule
  ScalarAccessBoardExactPmaObservedRvcFpTranslatedSigVersionWidthFaultSchedule
  ScalarAccessBoardExactPmaObservedRvcFpRamLowSigHighStoreFaultSchedule
  ScalarAccessBoardExactPmaObservedRvcFpRamLowSigHighStoreSuccessSchedule
  ScalarAccessBoardExactPmaRvcFpRamLowSigHighStoreSourceRoute
  ScalarAccessBoardExactPmaObservedRvcFpBareAlignedSigLoadFaultSchedule
  ScalarAccessBoardExactPmaObservedRvcFpBareSigStoreWidthFaultMatcher
  ScalarAccessBoardExactPmaSourceRvcFpBareSigStoreFaultSchedule
  ScalarAccessBoardExactPmaObservedRvcFpTranslatedAlignedSigLoadFaultSchedule.

Definition scalar_exact_board_mixed_observed_with_sig_fp_memory_input initial_ram disk sectors i s m : Prop :=
  scalar_exact_board_observed_rvc_fp_translated_aligned_sig_load_fault_input i s m \/
  scalar_exact_board_observed_rvc_fp_bare_aligned_sig_load_fault_input i s m \/
  scalar_exact_board_observed_rvc_fp_ram_low_sig_high_store_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_source_rvc_fp_ram_low_sig_high_store_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_rvc_fp_ram_low_sig_high_store_source_input i s m \/
  scalar_exact_board_observed_rvc_fp_ram_low_sig_high_store_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_bare_sig_version_store_fault_input i s m \/
  scalar_exact_board_observed_rvc_fp_bare_sig_version_width_fault_input i s m \/
  scalar_exact_board_observed_rvc_fp_translated_sig_version_width_fault_input i s m \/
  scalar_exact_board_observed_translated_fsd_sig_version_width_fault_input initial_ram disk sectors i s m \/
  scalar_exact_board_mixed_observed_input initial_ram disk sectors i s m \/
  scalar_exact_board_translated_aligned_sig_platform_load_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_translated_sig_version_fsw_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_translated_sig_platform_fsw_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_bare_sig_fsw_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_translated_sig_version_flw_success_input initial_ram disk sectors i s m.

Lemma scalar_exact_board_mixed_observed_with_sig_fp_memory_source_matcher initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_mixed_observed_with_sig_fp_memory_input initial_ram disk sectors).
Proof.
  unfold scalar_exact_board_mixed_observed_with_sig_fp_memory_input.
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_translated_aligned_sig_load_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_bare_aligned_sig_load_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_ram_low_sig_high_store_success_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_ram_low_sig_high_store_success_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_rvc_fp_ram_low_sig_high_store_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_ram_low_sig_high_store_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_bare_sig_version_store_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_bare_sig_version_width_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_translated_sig_version_width_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_labelled_matcher_from_mmio.
    apply scalar_exact_board_observed_translated_fsd_sig_version_width_fault_mmio_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  - apply scalar_exact_board_source_labelled_matcher_from_mmio.
    apply scalar_exact_board_mixed_observed_matcher.
  - apply scalar_exact_board_source_labelled_matcher_union.
    + apply scalar_exact_board_translated_aligned_sig_platform_load_source_matcher.
    + apply scalar_exact_board_source_labelled_matcher_union.
      * apply scalar_exact_board_observed_translated_sig_version_fsw_source_matcher.
      * apply scalar_exact_board_source_labelled_matcher_union.
        -- apply scalar_exact_board_observed_translated_sig_platform_fsw_source_matcher.
        -- apply scalar_exact_board_source_labelled_matcher_union.
           ++ apply scalar_exact_board_observed_bare_sig_fsw_source_matcher.
           ++ apply scalar_exact_board_observed_translated_sig_version_flw_source_matcher.
Qed.

Corollary scalar_exact_board_replay_mixed_observed_with_sig_fp_memory_from_reset
    (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z)
    inputs boundaries sf memf :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  sail_macro_schedule (sail_scalar_physical_effects board)
    (fun i s m => scalar_pmp_slot16_not_tor_locked s ->
      scalar_exact_board_mixed_observed_with_sig_fp_memory_input initial_ram disk sectors i s m /\
      scalar_pmp_slot16_round_safe 0x80000000 i s m)
    s0 (memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_source_labelled_schedule sys0 h0 observations sysf hf /\
    sail_schedule_outcomes (sail_scalar_physical_effects board) s0 (memory sys0) inputs boundaries
      (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sysf hf sf /\
    memf = memory sysf /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) boundaries /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros board sys0 h0 s0 memory Hschedule.
  eapply scalar_exact_board_source_labelled_replay_from_reset; [|exact Hschedule].
  apply scalar_exact_board_mixed_observed_with_sig_fp_memory_source_matcher.
Qed.

Corollary scalar_exact_board_replay_mixed_observed_with_fp_mmio_from_reset
    (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z)
    inputs boundaries sf memf :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  sail_macro_schedule (sail_scalar_physical_effects board)
    (fun i s m => scalar_pmp_slot16_not_tor_locked s ->
      (scalar_exact_board_mixed_observed_with_sig_fp_memory_input initial_ram disk sectors i s m \/
       scalar_exact_board_observed_translated_clint_fp_load_success_input initial_ram disk sectors i s m) /\
      scalar_pmp_slot16_round_safe 0x80000000 i s m)
    s0 (memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_source_labelled_schedule sys0 h0 observations sysf hf /\
    sail_schedule_outcomes (sail_scalar_physical_effects board) s0 (memory sys0) inputs boundaries
      (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sysf hf sf /\
    memf = memory sysf /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) boundaries /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros board sys0 h0 s0 memory Hschedule.
  eapply scalar_exact_board_source_labelled_replay_from_reset; [|exact Hschedule].
  apply scalar_exact_board_source_labelled_matcher_union.
  - apply scalar_exact_board_mixed_observed_with_sig_fp_memory_source_matcher.
  - apply scalar_exact_board_observed_translated_clint_fp_load_source_matcher.
Qed.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaObservedBareClintFpLoadSchedule
  ScalarAccessBoardExactPmaObservedBareMemoryFpLoadSchedule
  ScalarAccessBoardExactPmaObservedTranslatedMemoryFldspSchedule
  ScalarAccessBoardExactPmaObservedTranslatedClintFldspSchedule
  ScalarAccessBoardExactPmaObservedTranslatedTwoMemoryFldspSchedule
  ScalarAccessBoardExactPmaObservedMemoryFldSchedule
  ScalarAccessBoardExactPmaObservedBareSigFpLoadSchedule.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaObservedFpTranslatedClintStoreSchedule
  ScalarAccessBoardExactPmaObservedRvcFpClintRamFldspSchedule
  ScalarAccessBoardExactPmaObservedRvcFpClintRamFldSchedule
  ScalarAccessBoardExactPmaObservedRvcFpClintSigFldSchedule
  ScalarAccessBoardExactPmaObservedRvcFpClintSigFldspSchedule
  ScalarAccessBoardExactPmaObservedRvcFpClintClintFldSchedule
  ScalarAccessBoardExactPmaObservedRvcFpClintClintFldspSchedule
  ScalarAccessBoardExactPmaObservedRvcFpMemoryClintLoadSchedule
  ScalarAccessBoardExactPmaObservedRvcFpMemorySigLoadSchedule
  ScalarAccessBoardExactPmaObservedRvcFpClintBootRomFldSchedule
  ScalarAccessBoardExactPmaObservedRvcFpClintBootRomFldspSchedule
  ScalarAccessBoardExactPmaObservedRvcFpMemoryClintSplitFaultSchedule
  ScalarAccessBoardExactPmaObservedRvcFpMemorySigSplitFaultSchedule
  ScalarAccessBoardExactPmaObservedRvcFpMemoryHighProtectionFaultSchedule
  ScalarAccessBoardExactPmaObservedRvcFpClintSplitHighProtectionTrapSchedule
  ScalarAccessBoardExactPmaObservedRvcFpClintSplitHighNativeRejectTrapSchedule
  ScalarAccessBoardExactPmaObservedRvcFpRamLowClintHighStoreFaultSchedule
  ScalarAccessBoardExactPmaObservedRvcFpRamLowClintHighStoreSuccessSchedule
  ScalarAccessBoardExactPmaSourceRvcFpSplitLoadHighTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpSplitLoadHighPhysicalFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpSplitLoadLowPhysicalFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpSplitLoadAccessFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpSplitLoad
  ScalarAccessBoardExactPmaSourceRvcFpSingletonLoadPhysicalFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpFirstTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpServedLoadSchedule
  ScalarAccessBoardExactPmaSourceRvcFpLoad
  ScalarAccessBoardExactPmaSourceRvcFpSingletonMisalignedLoad
  ScalarAccessBoardExactPmaSourceRvcFpMemoryDisabled
  ScalarAccessBoardExactPmaSourceRawFpMemoryDisabled
  ScalarAccessBoardExactPmaSourceRawFpServedLoadSchedule
  ScalarAccessBoardExactPmaSourceRawFpAlignedClintStoreSchedule
  ScalarAccessBoardExactPmaSourceRawFpAlignedSigStoreSchedule
  ScalarAccessBoardExactPmaSourceRawFpLoadFirstTranslationTrap
  ScalarAccessBoardExactPmaSourceRawFpStoreFirstTranslationTrap
  ScalarAccessBoardExactPmaSourceRawFpSplitLoadHighTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpRamLowHighTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowHighTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowHighPmpFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowHighPmaFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerFirstStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerAlignedRamStoreSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerSingletonRamStoreSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerSplitRamStoreSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowSplitStore
  ScalarAccessBoardExactPmaSourceRawIntegerMisalignedRamStoreDispatch
  ScalarAccessBoardExactPmaSourceRawIntegerStoreDispatch
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowClintHighStoreAccessFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowSigHighStoreAccessFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedAlignedSigStoreSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedAlignedSigStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedAlignedSigNativeStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerBareAlignedSigNativeStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerMisalignedSigStoreFaultW4Schedule
  ScalarAccessBoardExactPmaSourceRawIntegerMisalignedSigStoreFaultW2Schedule
  ScalarAccessBoardExactPmaSourceRawIntegerMisalignedSigStoreFaultW8Schedule
  ScalarAccessBoardExactPmaSourceRawIntegerSigPlatformSplitStoreFault
  ScalarAccessBoardExactPmaSourceRawIntegerSigPlatformSplitStoreReservedFault
  ScalarAccessBoardExactPmaSourceRawIntegerAlignedClintStoreSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerAlignedClintStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerAlignedRamLoadSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerSingletonRamLoadSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerAlignedClintLoadSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerSplitRamLoadSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerAlignedLoadProtectionFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerAlignedLoadTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerAlignedLoadDispatch
  ScalarAccessBoardExactPmaSourceRawIntegerLoadDispatch
  ScalarAccessBoardExactPmaSourceRawIntegerMemory
  ScalarAccessBoardExactPmaSourceRawIntegerMisalignedLoadFirstTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerAlignedClintLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedAlignedSigLoadDeviceFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedAlignedSigLoadSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowHighLoadTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerPagedLoadLowPmaFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerPagedLoadLowPmpFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowHighLoadPmaFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowHighLoadPmpFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerBareMisalignedLoadPmaFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerBareMisalignedLoadPmpFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerFirstClintLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerClintLowHighLoadTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerClintLowHighLoadAccessFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerClintLowHighLoadProtectionFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedMisalignedClintSingletonLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedW2MisalignedClintLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedW4MisalignedClintLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerBareMisalignedClintLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerClintLowHighLoadSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowClintHighLoadSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowClintHighLoadAccessFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerBareAlignedSigLoadSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerBareAlignedSigLoadDeviceFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerBareAlignedClintLoadSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerBareAlignedClintLoadDeviceFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerBareAlignedNarrowClintLoadDeviceFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerMemoryLowSigHighLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerMemoryLowClintHighLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerMemoryLowHighLoadTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerMemoryLowHighLoadProtectionFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedSingletonRomPmpLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerBareMisalignedSigLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerBareMisalignedRomLoadPmpFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedMisalignedSigLoadTotalSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedFirstRangeRomPmpLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerMemoryLowSigHighLoadSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerSingletonRomLoadSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerSplitMemoryLoadSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRomLowClintHighLoadAccessFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRomLowClintHighLoadSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerClintLowHighStoreTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerClintLowHighStoreProtectionFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerClintLowHighStoreAccessFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerClintLowClintHighStoreSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerClintLowRamHighStoreSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerClintLowSigHighStoreSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerClintLowStore
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedMisalignedClintSingletonStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerBareMisalignedClintStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedMisalignedClintW8SingletonStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerFirstClintStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerAlignedRamStoreDispatch
  ScalarAccessBoardExactPmaSourceRawIntegerTwoFragmentRamStoreSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowSigHighStoreSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowClintHighStoreSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawFpAlignedSigStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpSingleRamStoreSchedule
  ScalarAccessBoardExactPmaSourceRawFpRamRamStoreSchedule
  ScalarAccessBoardExactPmaSourceRawFpSingletonLoadPhysicalFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpSplitLoadLowPhysicalFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpSplitLoadHighPhysicalFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpAlignedProtectionStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpRamLowHighStoreProtectionFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpFirstWordPhysicalStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpSingletonMisalignedProtectionStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedAlignedRamPmpLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedAlignedPmaLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpBareAlignedPhysicalLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedAlignedSigLoadDeviceFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedSigPlatformSplitLoadDeviceFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedAlignedSigPmpLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpBareAlignedDeviceLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedAlignedClintLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpBareMisalignedDeviceLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedMisalignedSigFirstLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedMisalignedClintLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpAlignedClintStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpMemory
  ScalarAccessBoardExactPmaSourceRawFpMisalignedSigStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpRamLowSigHighStoreDeviceFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpRamLowClintHighStoreDeviceFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedAlignedSigStoreDeviceFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedFirstRangeClintLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedRomLowClintHighLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedClintLowHighLoadProtectionFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedClintLowHighLoadTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedSingletonRomPmpLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedRamLowClintHighLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpClintLowHighStoreTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpClintLowHighStoreProtectionFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpClintLowClintHighStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpBareMisalignedClintStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedMisalignedClintStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpClintLowClintHighStoreSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawFpClintLowSigHighStoreSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawFpRamLowClintHighStoreSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawFpClintClintLoadSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawFpClintLowRamHighStoreSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawFpClintRamLoadSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawFpRamLowSigHighStoreSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawFpMemoryLowSigHighLoadSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedAlignedPmpLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpSigPlatformSplitStoreFault
  ScalarAccessBoardExactPmaSourceRawFpSigPlatformSplitStoreReservedFault
  ScalarAccessBoardExactPmaSourceRawFpSingletonMisalignedStore
  ScalarAccessBoardExactPmaSourceRawFpAlignedSigFswFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpAlignedStore
  ScalarAccessBoardExactPmaSourceRawFpAlignedLoad
  ScalarAccessBoardExactPmaSourceRawFpBareMisalignedPhysicalLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpSingletonMisalignedLoad
  ScalarAccessBoardExactPmaSourceRawFpTranslatedMemoryLowHighLoadTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedMemoryLowHighLoadAccessFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedClintLowHighLoadAccessFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpClintLowRomHighLoadSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawFpClintSigLoadSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedFirstLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpMemoryLowClintHighLoadSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawFpSplitLoad
  ScalarAccessBoardExactPmaSourceRawFpLoad
  ScalarAccessBoardExactPmaSourceRawFpFirstClintStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpRamLowClintHighStoreAccessFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpClintLowSigHighStorePmpFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpClintLowStore
  ScalarAccessBoardExactPmaSourceRawFpSplitStore
  ScalarAccessBoardExactPmaSourceRawFpStore
  ScalarAccessBoardExactPmaSourceRawFpMemory
  ScalarAccessBoardExactPmaSourceRawFpMisalignedSigStoreFaultW4Schedule
  ScalarAccessBoardExactPmaSourceRawFpBareW4MisalignedClintStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedW4MisalignedClintStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpRamLowSigHighStoreAccessFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpBareMisalignedClintLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpAlignedLoad
  ScalarAccessBoardExactPmaSourceRvcFpBareMisalignedSigLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpTranslatedMisalignedSigLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpTranslatedAlignedClintLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpBareAlignedDeviceLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpTranslatedAlignedSigLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpFirstWordTranslationStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpSingletonTranslationStoreFaultSchedule
  ScalarAccessBoardExactPmaRvcFpSingleRamStoreSchedule
  ScalarAccessBoardExactPmaSourceRvcFpBareMisalignedClintStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpAlignedClintStoreSuccessSchedule
  ScalarAccessBoardExactPmaSourceRvcFpAlignedSigStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpTranslatedMisalignedClintStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpAlignedClintStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpSingletonMisalignedProtectionStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpAlignedProtectionStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpFirstWordPhysicalStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpFirstClintStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpRamLowHighStoreProtectionFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpRamLowHighClintProtectionFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpRamLowHighTranslationFaultSchedule
  ScalarAccessBoardExactPmaRvcFpRamRamStoreSource
  ScalarAccessBoardExactPmaRvcFpRamRamStoreSchedule
  ScalarAccessBoardExactPmaSourceRvcFpFirstStoreFourFour
  ScalarAccessBoardExactPmaSourceRvcFpSplitStore
  ScalarAccessBoardExactPmaRvcFpRamLowClintHighStoreSourceRoute
  ScalarAccessBoardExactPmaRvcClintLowStoreSourceRoute
  ScalarAccessBoardExactPmaClassifiedRvcFpClintLowHighStoreFaultSchedule
  ScalarAccessBoardExactPmaObservedRvcFpClintLowHighStorePmaFaultSchedule
  ScalarAccessBoardExactPmaObservedRvcFpClintLowClintHighStoreFaultSchedule
  ScalarAccessBoardExactPmaObservedRvcFpClintLowClintHighStoreSuccessSchedule
  ScalarAccessBoardExactPmaObservedRvcFpClintLowHighStoreTranslationFaultSchedule
  ScalarAccessBoardExactPmaObservedRvcFpClintLowSigHighStorePmpFaultSchedule
  ScalarAccessBoardExactPmaObservedRvcFpClintLowRamHighStorePmpFaultSchedule
  ScalarAccessBoardExactPmaObservedRvcFpClintLowSigHighStoreSuccessSchedule
  ScalarAccessBoardExactPmaIndexedReplay.

Definition scalar_exact_board_mixed_observed_with_fp_memory_input initial_ram disk sectors i s m : Prop :=
  scalar_exact_board_observed_translated_aligned_fp_clint_store_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_translated_aligned_rvc_fp_clint_store_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_fp_clint_high_translation_trap_input i s m \/
  scalar_exact_board_observed_rvc_fp_clint_high_translation_trap_input i s m \/
  scalar_exact_board_observed_rvc_fp_memory_clint_split_fault_input i s m \/
  scalar_exact_board_observed_rvc_fp_memory_sig_split_fault_input i s m \/
  scalar_exact_board_observed_rvc_fp_memory_high_protection_fault_input i s m \/
  scalar_exact_board_observed_rvc_fp_clint_split_high_protection_trap_input i s m \/
  scalar_exact_board_observed_rvc_fp_clint_split_high_native_reject_trap_input i s m \/
  scalar_exact_board_source_rvc_fp_split_load_high_translation_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_split_load_high_physical_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_split_load_low_physical_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_split_load_access_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_split_load_input i s m \/
  scalar_exact_board_source_rvc_fp_singleton_load_physical_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_first_translation_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_served_load_input i s m \/
  scalar_exact_board_source_rvc_fp_load_input i s m \/
  scalar_exact_board_source_rvc_fp_singleton_misaligned_load_input i s m \/
  scalar_exact_board_source_rvc_fp_memory_disabled_input i s m \/
  scalar_exact_board_source_raw_fp_memory_disabled_input i s m \/
  scalar_exact_board_source_raw_fp_served_load_input i s m \/
  scalar_exact_board_source_raw_fp_aligned_clint_store_input i s m \/
  scalar_exact_board_source_raw_fp_aligned_sig_store_input i s m \/
  scalar_exact_board_source_raw_fp_load_first_translation_input i s m \/
  scalar_exact_board_source_raw_fp_store_first_translation_input i s m \/
  scalar_exact_board_source_raw_fp_split_load_high_translation_fault_input i s m \/
  scalar_exact_board_source_raw_fp_ram_low_high_translation_fault_input i s m \/
  scalar_exact_board_source_raw_integer_ram_low_high_translation_fault_input i s m \/
  scalar_exact_board_source_raw_integer_ram_low_high_pmp_fault_input i s m \/
  scalar_exact_board_source_raw_integer_ram_low_high_pma_fault_input i s m \/
  scalar_exact_board_source_raw_integer_first_store_fault_input i s m \/
  scalar_exact_board_source_raw_integer_aligned_ram_store_input i s m \/
  scalar_exact_board_source_raw_integer_singleton_ram_store_input i s m \/
  scalar_exact_board_source_raw_integer_split_ram_store_input i s m \/
  scalar_exact_board_source_raw_integer_ram_low_split_store_input i s m \/
  scalar_exact_board_source_raw_integer_misaligned_ram_store_dispatch_input i s m \/
  scalar_exact_board_source_raw_integer_store_dispatch_input i s m \/
  scalar_exact_board_source_raw_integer_ram_low_clint_high_store_access_fault_input i s m \/
  scalar_exact_board_source_raw_integer_ram_low_sig_high_store_access_fault_input i s m \/
  scalar_exact_board_source_raw_integer_translated_aligned_sig_store_input i s m \/
  scalar_exact_board_source_raw_integer_translated_aligned_sig_store_fault_input i s m \/
  scalar_exact_board_source_raw_integer_translated_aligned_sig_native_store_fault_input i s m \/
  scalar_exact_board_source_raw_integer_bare_aligned_sig_native_store_fault_input i s m \/
  scalar_exact_board_source_raw_integer_misaligned_sig_w4_store_fault_input i s m \/
  scalar_exact_board_source_raw_integer_misaligned_sig_w2_store_fault_input i s m \/
  scalar_exact_board_source_raw_integer_misaligned_sig_w8_store_fault_input i s m \/
  scalar_exact_board_source_raw_integer_sig_platform_split_store_fault_input i s m \/
  scalar_exact_board_source_raw_integer_sig_platform_split_store_reserved_fault_input i s m \/
  scalar_exact_board_source_raw_integer_aligned_clint_store_input initial_ram disk sectors i s m \/
  scalar_exact_board_source_raw_integer_aligned_clint_store_fault_input i s m \/
  scalar_exact_board_source_raw_integer_aligned_ram_load_input i s m \/
  scalar_exact_board_source_raw_integer_singleton_ram_load_input i s m \/
  scalar_exact_board_source_raw_integer_aligned_clint_load_input i s m \/
  scalar_exact_board_source_raw_integer_split_ram_load_input i s m \/
  scalar_exact_board_source_raw_integer_aligned_load_protection_fault_input i s m \/
  scalar_exact_board_source_raw_integer_aligned_load_translation_fault_input i s m \/
  scalar_exact_board_source_raw_integer_aligned_load_dispatch_input i s m \/
  scalar_exact_board_source_raw_integer_load_dispatch_input i s m \/
  scalar_exact_board_source_raw_integer_memory_input i s m \/
  scalar_exact_board_source_raw_integer_misaligned_load_first_translation_fault_input i s m \/
  scalar_exact_board_source_raw_integer_aligned_clint_load_fault_input i s m \/
  scalar_exact_board_source_raw_integer_translated_aligned_sig_load_device_fault_input i s m \/
  scalar_exact_board_source_raw_integer_translated_aligned_sig_load_success_input i s m \/
  scalar_exact_board_source_raw_integer_ram_low_high_load_translation_fault_input i s m \/
  scalar_exact_board_source_raw_integer_paged_load_low_pma_fault_input i s m \/
  scalar_exact_board_source_raw_integer_paged_load_low_pmp_fault_input i s m \/
  scalar_exact_board_source_raw_integer_ram_low_high_load_pma_fault_input i s m \/
  scalar_exact_board_source_raw_integer_ram_low_high_load_pmp_fault_input i s m \/
  scalar_exact_board_source_raw_integer_bare_misaligned_load_pma_fault_input i s m \/
  scalar_exact_board_source_raw_integer_bare_misaligned_load_pmp_fault_input i s m \/
  scalar_exact_board_source_raw_integer_first_clint_load_fault_input i s m \/
  scalar_exact_board_source_raw_integer_clint_low_high_load_translation_fault_input i s m \/
  scalar_exact_board_source_raw_integer_clint_low_high_load_access_fault_input i s m \/
  scalar_exact_board_source_raw_integer_clint_low_high_load_protection_fault_input i s m \/
  scalar_exact_board_source_raw_integer_translated_misaligned_clint_singleton_load_fault_input i s m \/
  scalar_exact_board_source_raw_integer_translated_w2_misaligned_clint_load_fault_input i s m \/
  scalar_exact_board_source_raw_integer_translated_w4_misaligned_clint_load_fault_input i s m \/
  scalar_exact_board_source_raw_integer_bare_misaligned_clint_load_fault_input initial_ram disk sectors i s m \/
  scalar_exact_board_source_raw_integer_clint_low_high_load_success_input i s m \/
  scalar_exact_board_source_raw_integer_ram_low_clint_high_load_success_input i s m \/
  scalar_exact_board_source_raw_integer_ram_low_clint_high_load_access_fault_input i s m \/
  scalar_exact_board_source_raw_integer_bare_aligned_sig_load_success_input i s m \/
  scalar_exact_board_source_raw_integer_bare_aligned_sig_load_device_fault_input i s m \/
  scalar_exact_board_source_raw_integer_bare_aligned_clint_load_success_input i s m \/
  scalar_exact_board_source_raw_integer_bare_aligned_clint_load_device_fault_input i s m \/
  scalar_exact_board_source_raw_integer_bare_aligned_narrow_clint_load_device_fault_input i s m \/
  scalar_exact_board_source_raw_integer_memory_low_sig_high_load_fault_input initial_ram disk sectors i s m \/
  scalar_exact_board_source_raw_integer_memory_low_clint_high_load_fault_input initial_ram disk sectors i s m \/
  scalar_exact_board_source_raw_integer_memory_low_high_load_translation_fault_input initial_ram disk sectors i s m \/
  scalar_exact_board_source_raw_integer_memory_low_high_load_protection_fault_input initial_ram disk sectors i s m \/
  scalar_exact_board_source_raw_integer_translated_singleton_rom_pmp_load_fault_input initial_ram disk sectors i s m \/
  scalar_exact_board_source_raw_integer_bare_misaligned_sig_load_fault_input i s m \/
  scalar_exact_board_source_raw_integer_bare_misaligned_rom_load_pmp_fault_input initial_ram disk sectors i s m \/
  scalar_exact_board_source_raw_integer_translated_misaligned_sig_load_total_input i s m \/
  scalar_exact_board_source_raw_integer_translated_first_range_rom_pmp_load_fault_input initial_ram disk sectors i s m \/
  scalar_exact_board_source_raw_integer_memory_low_sig_high_load_success_input i s m \/
  scalar_exact_board_source_raw_integer_singleton_rom_load_input i s m \/
  scalar_exact_board_source_raw_integer_split_memory_load_input i s m \/
  scalar_exact_board_source_raw_integer_rom_low_clint_high_load_access_fault_input i s m \/
  scalar_exact_board_source_raw_integer_rom_low_clint_high_load_success_input i s m \/
  scalar_exact_board_source_raw_integer_clint_low_high_store_translation_fault_input i s m \/
  scalar_exact_board_source_raw_integer_clint_low_high_store_protection_fault_input i s m \/
  scalar_exact_board_source_raw_integer_clint_low_high_store_access_fault_input i s m \/
  scalar_exact_board_source_raw_integer_clint_low_clint_high_store_success_input i s m \/
  scalar_exact_board_source_raw_integer_clint_low_ram_high_store_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_source_raw_integer_clint_low_sig_high_store_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_source_raw_integer_clint_low_store_source_input i s m \/
  scalar_exact_board_source_raw_integer_translated_misaligned_clint_singleton_store_fault_input i s m \/
  scalar_exact_board_source_raw_integer_bare_misaligned_clint_store_fault_input i s m \/
  scalar_exact_board_source_raw_integer_translated_misaligned_clint_w8_singleton_store_fault_input i s m \/
  scalar_exact_board_source_raw_integer_first_clint_store_fault_input i s m \/
  scalar_exact_board_source_raw_integer_aligned_ram_store_dispatch_input i s m \/
  scalar_exact_board_source_raw_integer_two_fragment_ram_store_input initial_ram disk sectors i s m \/
  scalar_exact_board_source_raw_integer_ram_low_sig_high_store_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_source_raw_integer_ram_low_clint_high_store_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_source_raw_fp_aligned_sig_fsd_fault_input i s m \/
  scalar_exact_board_source_raw_fp_single_ram_store_input i s m \/
  scalar_exact_board_source_raw_fp_ram_ram_store_input i s m \/
  scalar_exact_board_source_raw_fp_singleton_load_physical_fault_input i s m \/
  scalar_exact_board_source_raw_fp_split_load_low_physical_fault_input i s m \/
  scalar_exact_board_source_raw_fp_split_load_high_physical_fault_input i s m \/
  scalar_exact_board_source_raw_fp_aligned_protection_store_fault_input i s m \/
  scalar_exact_board_source_raw_fp_ram_low_high_store_protection_fault_input i s m \/
  scalar_exact_board_source_raw_fp_first_word_physical_store_fault_input i s m \/
  scalar_exact_board_source_raw_fp_singleton_misaligned_protection_store_fault_input i s m \/
  scalar_exact_board_source_raw_fp_translated_aligned_ram_pmp_load_fault_input i s m \/
  scalar_exact_board_source_raw_fp_translated_aligned_pma_load_fault_input i s m \/
  scalar_exact_board_source_raw_fp_bare_aligned_physical_load_fault_input i s m \/
  scalar_exact_board_source_raw_fp_translated_aligned_sig_load_device_fault_input i s m \/
  scalar_exact_board_source_raw_fp_translated_sig_platform_split_load_device_fault_input i s m \/
  scalar_exact_board_source_raw_fp_translated_aligned_sig_pmp_load_fault_input i s m \/
  scalar_exact_board_source_raw_fp_bare_aligned_device_load_fault_input i s m \/
  scalar_exact_board_source_raw_fp_translated_aligned_clint_load_fault_input i s m \/
  scalar_exact_board_source_raw_fp_bare_misaligned_device_load_fault_input i s m \/
  scalar_exact_board_source_raw_fp_translated_misaligned_sig_first_load_fault_input i s m \/
  scalar_exact_board_source_raw_fp_translated_misaligned_clint_load_fault_input i s m \/
  scalar_exact_board_source_raw_fp_aligned_clint_store_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_memory_input i s m \/
  scalar_exact_board_source_raw_fp_misaligned_sig_store_fault_input i s m \/
  scalar_exact_board_source_raw_fp_ram_low_sig_high_store_device_fault_input i s m \/
  scalar_exact_board_source_raw_fp_ram_low_clint_high_store_device_fault_input i s m \/
  scalar_exact_board_source_raw_fp_translated_aligned_sig_store_device_fault_input i s m \/
  scalar_exact_board_source_raw_fp_translated_first_range_clint_load_fault_input i s m \/
  scalar_exact_board_source_raw_fp_translated_rom_low_clint_high_load_fault_input i s m \/
  scalar_exact_board_source_raw_fp_translated_clint_low_high_load_protection_fault_input i s m \/
  scalar_exact_board_source_raw_fp_translated_clint_low_high_load_translation_fault_input i s m \/
  scalar_exact_board_source_raw_fp_translated_singleton_rom_pmp_load_fault_input i s m \/
  scalar_exact_board_source_raw_fp_translated_ram_low_clint_high_load_fault_input i s m \/
  scalar_exact_board_source_raw_fp_clint_low_high_store_translation_fault_input i s m \/
  scalar_exact_board_source_raw_fp_clint_low_high_store_protection_fault_input i s m \/
  scalar_exact_board_source_raw_fp_clint_low_clint_high_store_fault_input i s m \/
  scalar_exact_board_source_raw_fp_bare_misaligned_clint_store_fault_input i s m \/
  scalar_exact_board_source_raw_fp_translated_misaligned_clint_store_fault_input i s m \/
  scalar_exact_board_source_raw_fp_clint_low_clint_high_store_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_source_raw_fp_clint_low_sig_high_store_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_source_raw_fp_ram_low_clint_high_store_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_source_raw_fp_clint_clint_load_success_input i s m \/
  scalar_exact_board_source_raw_fp_clint_low_ram_high_store_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_source_raw_fp_clint_ram_load_success_input i s m \/
  scalar_exact_board_source_raw_fp_ram_low_sig_high_store_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_source_raw_fp_memory_low_sig_high_load_success_input i s m \/
  scalar_exact_board_source_raw_fp_translated_aligned_pmp_load_fault_input i s m \/
  scalar_exact_board_source_raw_fp_sig_platform_split_store_fault_input i s m \/
  scalar_exact_board_source_raw_fp_sig_platform_split_store_reserved_fault_input i s m \/
  scalar_exact_board_source_raw_fp_singleton_misaligned_store_input i s m \/
  scalar_exact_board_source_raw_fp_aligned_sig_fsw_fault_input i s m \/
  scalar_exact_board_source_raw_fp_aligned_store_input i s m \/
  scalar_exact_board_source_raw_fp_aligned_load_input i s m \/
  scalar_exact_board_source_raw_fp_bare_misaligned_physical_load_fault_input i s m \/
  scalar_exact_board_source_raw_fp_singleton_misaligned_load_input i s m \/
  scalar_exact_board_source_raw_fp_translated_memory_low_high_load_translation_fault_input i s m \/
  scalar_exact_board_source_raw_fp_translated_memory_low_high_load_access_fault_input i s m \/
  scalar_exact_board_source_raw_fp_translated_clint_low_high_load_access_fault_input i s m \/
  scalar_exact_board_source_raw_fp_clint_low_rom_high_load_success_input i s m \/
  scalar_exact_board_source_raw_fp_clint_sig_load_success_input i s m \/
  scalar_exact_board_source_raw_fp_translated_first_load_fault_input i s m \/
  scalar_exact_board_source_raw_fp_memory_low_clint_high_load_success_input i s m \/
  scalar_exact_board_source_raw_fp_split_load_input i s m \/
  scalar_exact_board_source_raw_fp_load_input i s m \/
  scalar_exact_board_source_raw_fp_first_clint_store_fault_input i s m \/
  scalar_exact_board_source_raw_fp_ram_low_clint_high_store_access_fault_input i s m \/
  scalar_exact_board_source_raw_fp_clint_low_sig_high_store_pmp_fault_input i s m \/
  scalar_exact_board_source_raw_fp_clint_low_store_source_input i s m \/
  scalar_exact_board_source_raw_fp_split_store_input i s m \/
  scalar_exact_board_source_raw_fp_store_input i s m \/
  scalar_exact_board_source_raw_fp_memory_input i s m \/
  scalar_exact_board_source_raw_fp_misaligned_sig_w4_store_fault_input i s m \/
  scalar_exact_board_source_raw_fp_bare_w4_misaligned_clint_store_fault_input i s m \/
  scalar_exact_board_source_raw_fp_translated_w4_misaligned_clint_store_fault_input i s m \/
  scalar_exact_board_source_raw_fp_ram_low_sig_high_store_access_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_bare_misaligned_clint_load_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_aligned_load_input i s m \/
  scalar_exact_board_source_rvc_fp_bare_misaligned_sig_load_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_translated_misaligned_sig_load_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_translated_aligned_clint_load_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_bare_aligned_device_load_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_translated_aligned_sig_load_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_first_word_translation_store_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_singleton_translation_store_fault_input i s m \/
  scalar_exact_board_rvc_fp_single_ram_store_source_input initial_ram disk sectors i s m \/
  scalar_exact_board_source_rvc_fp_bare_misaligned_clint_store_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_aligned_clint_store_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_source_rvc_fp_aligned_sig_fsd_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_translated_misaligned_clint_store_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_aligned_clint_store_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_singleton_misaligned_protection_store_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_aligned_protection_store_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_first_word_physical_store_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_first_clint_store_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_ram_low_high_store_protection_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_ram_low_high_clint_protection_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_ram_low_high_translation_fault_input i s m \/
  scalar_exact_board_rvc_fp_ram_ram_store_source_input initial_ram disk sectors i s m \/
  scalar_exact_board_source_rvc_fp_first_store_4_4_input i s m \/
  scalar_exact_board_source_rvc_fp_split_store_input i s m \/
  scalar_exact_board_rvc_fp_ram_low_clint_high_store_source_input i s m \/
  scalar_exact_board_observed_rvc_fp_ram_low_clint_high_store_fault_input i s m \/
  scalar_exact_board_observed_rvc_fp_ram_low_clint_high_store_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_rvc_fp_clint_low_store_source_input i s m \/
  scalar_exact_board_classified_rvc_fp_clint_low_high_store_fault_input i s m \/
  scalar_exact_board_observed_rvc_fp_clint_low_high_store_pma_fault_input i s m \/
  scalar_exact_board_source_rvc_fp_clint_low_clint_high_store_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_rvc_fp_clint_low_clint_high_store_fault_input i s m \/
  scalar_exact_board_observed_rvc_fp_clint_low_high_store_translation_fault_input i s m \/
  scalar_exact_board_observed_rvc_fp_clint_low_sig_high_store_pmp_fault_input i s m \/
  scalar_exact_board_observed_rvc_fp_clint_low_ram_high_store_pmp_fault_input i s m \/
  scalar_exact_board_observed_rvc_fp_clint_low_sig_high_store_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_source_rvc_fp_clint_low_sig_high_store_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_rvc_fp_translated_aligned_clint_load_fault_input i s m \/
  scalar_exact_board_observed_rvc_fp_bare_aligned_clint_load_fault_input i s m \/
  scalar_exact_board_mixed_observed_with_sig_fp_memory_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_translated_clint_fp_load_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_translated_boot_rom_fp_load_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_translated_two_memory_fp_load_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_translated_ram_clint_fld_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_translated_clint_boot_rom_fld_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_translated_boot_rom_clint_fld_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_translated_clint_sig_fld_success_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_rvc_fp_clint_sig_fld_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_rvc_fp_clint_sig_fldsp_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_rvc_fp_clint_ram_fldsp_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_rvc_fp_clint_ram_fld_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_clint_ram_fld_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_rvc_fp_clint_clint_fld_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_rvc_fp_clint_clint_fldsp_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_rvc_fp_clint_boot_rom_fld_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_rvc_fp_clint_boot_rom_fldsp_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_clint_clint_fld_input initial_ram disk sectors i s m \/
  (exists stack, scalar_exact_board_observed_rvc_fp_memory_clint_load_input
    initial_ram disk sectors stack i s m) \/
  (exists stack, scalar_exact_board_observed_rvc_fp_memory_sig_load_input
    initial_ram disk sectors stack i s m) \/
  scalar_exact_board_observed_bare_clint_fp_load_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_bare_memory_fp_load_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_bare_sig_fp_load_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_bare_memory_fldsp_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_translated_memory_fldsp_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_bare_clint_fldsp_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_translated_clint_fldsp_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_translated_two_memory_fldsp_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_bare_memory_fld_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_translated_memory_fld_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_bare_clint_fld_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_translated_clint_fld_input initial_ram disk sectors i s m \/
  scalar_exact_board_observed_translated_two_memory_fld_input initial_ram disk sectors i s m.

Lemma scalar_exact_board_mixed_observed_with_fp_memory_source_matcher initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_mixed_observed_with_fp_memory_input initial_ram disk sectors).
Proof.
  unfold scalar_exact_board_mixed_observed_with_fp_memory_input.
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_translated_aligned_fp_clint_store_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_translated_aligned_rvc_fp_clint_store_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_fp_clint_high_translation_trap_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_clint_high_translation_trap_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_memory_clint_split_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_memory_sig_split_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_memory_high_protection_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_clint_split_high_protection_trap_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_clint_split_high_native_reject_trap_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_split_load_high_translation_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_split_load_high_physical_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_split_load_low_physical_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_split_load_access_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_split_load_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_singleton_load_physical_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_first_translation_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_served_load_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_load_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_singleton_misaligned_load_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_memory_disabled_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_raw_fp_memory_disabled_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_raw_fp_served_load_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_aligned_clint_store_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_aligned_sig_store_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_load_first_translation_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_store_first_translation_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_split_load_high_translation_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_ram_low_high_translation_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_ram_low_high_translation_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_ram_low_high_pmp_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_ram_low_high_pma_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_first_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_aligned_ram_store_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_singleton_ram_store_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_split_ram_store_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_ram_low_split_store_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_misaligned_ram_store_dispatch_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_store_dispatch_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_ram_low_clint_high_store_access_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_ram_low_sig_high_store_access_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_translated_aligned_sig_store_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_translated_aligned_sig_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_translated_aligned_sig_native_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_bare_aligned_sig_native_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_misaligned_sig_w4_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_misaligned_sig_w2_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_misaligned_sig_w8_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_sig_platform_split_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_sig_platform_split_store_reserved_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_aligned_clint_store_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_aligned_clint_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_aligned_ram_load_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_singleton_ram_load_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_aligned_clint_load_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_split_ram_load_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_aligned_load_protection_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_aligned_load_translation_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_aligned_load_dispatch_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_load_dispatch_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_memory_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_misaligned_load_first_translation_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_aligned_clint_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_translated_aligned_sig_load_device_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_translated_aligned_sig_load_success_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_ram_low_high_load_translation_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_paged_load_low_pma_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_paged_load_low_pmp_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_ram_low_high_load_pma_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_ram_low_high_load_pmp_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_bare_misaligned_load_pma_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_bare_misaligned_load_pmp_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_first_clint_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_clint_low_high_load_translation_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_clint_low_high_load_access_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_clint_low_high_load_protection_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_translated_misaligned_clint_singleton_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_translated_w2_misaligned_clint_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_translated_w4_misaligned_clint_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_bare_misaligned_clint_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_clint_low_high_load_success_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_ram_low_clint_high_load_success_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_ram_low_clint_high_load_access_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_bare_aligned_sig_load_success_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_bare_aligned_sig_load_device_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_bare_aligned_clint_load_success_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_bare_aligned_clint_load_device_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_bare_aligned_narrow_clint_load_device_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_memory_low_sig_high_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_memory_low_clint_high_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_memory_low_high_load_translation_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_memory_low_high_load_protection_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_translated_singleton_rom_pmp_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_bare_misaligned_sig_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_bare_misaligned_rom_load_pmp_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_translated_misaligned_sig_load_total_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_translated_first_range_rom_pmp_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_memory_low_sig_high_load_success_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_singleton_rom_load_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_split_memory_load_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_rom_low_clint_high_load_access_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_rom_low_clint_high_load_success_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_clint_low_high_store_translation_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_clint_low_high_store_protection_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_clint_low_high_store_access_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_clint_low_clint_high_store_success_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_clint_low_ram_high_store_success_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_clint_low_sig_high_store_success_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_clint_low_store_source_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_translated_misaligned_clint_singleton_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_bare_misaligned_clint_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_translated_misaligned_clint_w8_singleton_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_first_clint_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_aligned_ram_store_dispatch_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_two_fragment_ram_store_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_ram_low_sig_high_store_success_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_integer_ram_low_clint_high_store_success_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_aligned_sig_fsd_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_single_ram_store_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_ram_ram_store_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_singleton_load_physical_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_split_load_low_physical_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_split_load_high_physical_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_aligned_protection_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_ram_low_high_store_protection_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_first_word_physical_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_singleton_misaligned_protection_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_translated_aligned_ram_pmp_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_translated_aligned_pma_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_bare_aligned_physical_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_translated_aligned_sig_load_device_fault_source_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_translated_sig_platform_split_load_device_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_translated_aligned_sig_pmp_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_bare_aligned_device_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_translated_aligned_clint_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_bare_misaligned_device_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_translated_misaligned_sig_first_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_translated_misaligned_clint_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_aligned_clint_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_rvc_fp_memory_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_misaligned_sig_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_ram_low_sig_high_store_device_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_ram_low_clint_high_store_device_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_translated_aligned_sig_store_device_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_translated_first_range_clint_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_translated_rom_low_clint_high_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_translated_clint_low_high_load_protection_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_translated_clint_low_high_load_translation_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_translated_singleton_rom_pmp_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_translated_ram_low_clint_high_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_clint_low_high_store_translation_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_clint_low_high_store_protection_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_clint_low_clint_high_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_bare_misaligned_clint_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_translated_misaligned_clint_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_clint_low_clint_high_store_success_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_clint_low_sig_high_store_success_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_ram_low_clint_high_store_success_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_clint_clint_load_success_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_clint_low_ram_high_store_success_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_clint_ram_load_success_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_ram_low_sig_high_store_success_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_memory_low_sig_high_load_success_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_translated_aligned_pmp_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_sig_platform_split_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_sig_platform_split_store_reserved_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_singleton_misaligned_store_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_aligned_sig_fsw_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_aligned_store_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_aligned_load_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_bare_misaligned_physical_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_singleton_misaligned_load_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_translated_memory_low_high_load_translation_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_translated_memory_low_high_load_access_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_translated_clint_low_high_load_access_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_clint_low_rom_high_load_success_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_clint_sig_load_success_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_translated_first_load_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_memory_low_clint_high_load_success_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_split_load_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_load_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_first_clint_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_ram_low_clint_high_store_access_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_clint_low_sig_high_store_pmp_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_clint_low_store_source_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_split_store_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_store_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_memory_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_misaligned_sig_w4_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_bare_w4_misaligned_clint_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_translated_w4_misaligned_clint_store_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply (scalar_exact_board_source_raw_fp_ram_low_sig_high_store_access_fault_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_bare_misaligned_clint_load_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_aligned_load_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_bare_misaligned_sig_load_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_translated_misaligned_sig_load_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_translated_aligned_clint_load_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_bare_aligned_device_load_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_translated_aligned_sig_load_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_first_word_translation_store_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_singleton_translation_store_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_rvc_fp_single_ram_store_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_bare_misaligned_clint_store_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_aligned_clint_store_success_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_aligned_sig_fsd_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_translated_misaligned_clint_store_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_aligned_clint_store_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_singleton_misaligned_protection_store_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_aligned_protection_store_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_first_word_physical_store_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_first_clint_store_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_ram_low_high_store_protection_fault_matcher. }
  eapply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_ram_low_high_clint_protection_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_ram_low_high_translation_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_rvc_fp_ram_ram_store_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_first_store_4_4_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_split_store_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_rvc_fp_ram_low_clint_high_store_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_ram_low_clint_high_store_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_ram_low_clint_high_store_success_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_rvc_fp_clint_low_store_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_classified_rvc_fp_clint_low_high_store_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_clint_low_high_store_pma_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_clint_low_clint_high_store_success_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_clint_low_clint_high_store_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_clint_low_high_store_translation_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_clint_low_sig_high_store_pmp_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_clint_low_ram_high_store_pmp_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_clint_low_sig_high_store_success_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_rvc_fp_clint_low_sig_high_store_success_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_translated_aligned_clint_load_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_bare_aligned_clint_load_fault_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_mixed_observed_with_sig_fp_memory_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_translated_clint_fp_load_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_translated_boot_rom_fp_load_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_translated_two_memory_fp_load_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_translated_ram_clint_fld_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_translated_clint_boot_rom_fld_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_translated_boot_rom_clint_fld_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_translated_clint_sig_fld_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_clint_sig_fld_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_clint_sig_fldsp_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_clint_ram_fldsp_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_clint_ram_fld_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_clint_ram_fld_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_clint_clint_fld_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_clint_clint_fldsp_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_clint_boot_rom_fld_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_rvc_fp_clint_boot_rom_fldsp_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_clint_clint_fld_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_labelled_matcher_indexed.
    intro stack. apply scalar_exact_board_observed_rvc_fp_memory_clint_load_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_source_labelled_matcher_indexed.
    intro stack. apply scalar_exact_board_observed_rvc_fp_memory_sig_load_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_bare_clint_fp_load_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_bare_memory_fp_load_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_bare_sig_fp_load_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_bare_memory_fldsp_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_translated_memory_fldsp_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_bare_clint_fldsp_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_translated_clint_fldsp_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_translated_two_memory_fldsp_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_bare_memory_fld_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_translated_memory_fld_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_bare_clint_fld_source_matcher. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { apply scalar_exact_board_observed_translated_clint_fld_source_matcher. }
  apply scalar_exact_board_observed_translated_two_memory_fld_source_matcher.
Qed.

Corollary scalar_exact_board_replay_mixed_observed_with_fp_memory_from_reset
    (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z)
    inputs boundaries sf memf :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  sail_macro_schedule (sail_scalar_physical_effects board)
    (fun i s m => scalar_pmp_slot16_not_tor_locked s ->
      (scalar_exact_board_mixed_observed_with_fp_memory_input initial_ram disk sectors i s m) /\
      scalar_pmp_slot16_round_safe 0x80000000 i s m)
    s0 (memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_source_labelled_schedule sys0 h0 observations sysf hf /\
    sail_schedule_outcomes (sail_scalar_physical_effects board) s0 (memory sys0) inputs boundaries
      (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sysf hf sf /\
    memf = memory sysf /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) boundaries /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros board sys0 h0 s0 memory Hschedule.
  eapply scalar_exact_board_source_labelled_replay_from_reset; [|exact Hschedule].
  apply scalar_exact_board_mixed_observed_with_fp_memory_source_matcher.
Qed.
