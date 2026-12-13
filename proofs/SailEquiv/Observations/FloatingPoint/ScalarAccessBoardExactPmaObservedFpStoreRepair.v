(** * Cache-repairable replay for admitted integer and floating-point stores *)
From RocqVMProofs.SailEquiv Require Import SailBridge
  ScalarAccessBoardExactPmaCacheRepairableSchedule
  ScalarAccessBoardExactPmaObservedFpAlignedStoreSchedule
  ScalarAccessBoardExactPmaObservedSingleRangeRvcFpStoreSchedule
  ScalarAccessBoardExactPmaObservedSplitRvcFpStoreSchedule
  ScalarAccessBoardExactPmaObservedFpMisalignedStoreSchedule
  ScalarAccessBoardExactPmaObservedFpSplitStoreSchedule
  ScalarAccessBoardExactPmaObservedFpSplitStoreHighTranslationTrapSchedule
  ScalarAccessBoardExactPmaObservedRvcFpSplitStoreHighTranslationTrapSchedule
  ScalarAccessBoardExactPmaObservedRvcFpTranslatedAlignedStorePhysicalTrapSchedule
  ScalarAccessBoardExactPmaObservedRvcFpBareAlignedStorePhysicalTrapSchedule
  ScalarAccessBoardExactPmaObservedRvcFpSplitStoreHighPhysicalTrapSchedule
  ScalarAccessBoardExactPmaObservedRvcFpSingletonStorePhysicalTrapSchedule
  ScalarAccessBoardExactPmaObservedRvcFpSplitStoreLowPhysicalTrap
  ScalarAccessBoardExactPmaObservedRvcFpStoreFirstTranslationTrapMatcher
  ScalarAccessBoardExactPmaObservedFpSplitStoreHighPhysicalTrapSchedule
  ScalarAccessBoardExactPmaObservedFpMisalignedStoreFirstPhysicalTrapSchedule
  ScalarAccessBoardExactPmaObservedFpStoreFirstTranslationTrapSchedule
  ScalarAccessBoardExactPmaObservedFpTranslatedAlignedStorePhysicalTrapSchedule
  ScalarAccessBoardExactPmaObservedFpBareAlignedStorePhysicalTrapSchedule.

Definition scalar_exact_board_observed_ram_store_repair_input initial_ram disk sectors i s mem :=
  scalar_exact_board_integer_or_fp_store_repair_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_single_range_fsdsp_repair_input i s mem \/
  scalar_exact_board_observed_single_range_fsd_repair_input i s mem \/
  scalar_exact_board_observed_split_compressed_fp_store_repair_input i s mem \/
  scalar_exact_board_observed_fp_misaligned_store_repair_input i s mem \/
  scalar_exact_board_observed_fp_split_store_repair_input i s mem \/
  scalar_exact_board_observed_fp_split_store_high_translation_trap_repair_input i s mem \/
  scalar_exact_board_observed_rvc_fp_split_store_high_translation_trap_repair_input i s mem \/
  scalar_exact_board_observed_fp_split_store_high_physical_trap_repair_input i s mem \/
  scalar_exact_board_observed_rvc_fp_split_store_high_physical_trap_repair_input i s mem \/
  scalar_exact_board_observed_fp_misaligned_store_first_physical_trap_input i s mem \/
  scalar_exact_board_observed_rvc_fp_singleton_store_physical_trap_input i s mem \/
  scalar_exact_board_observed_rvc_fp_split_store_low_physical_trap_input i s mem \/
  scalar_exact_board_observed_fp_store_first_translation_trap_input i s mem \/
  scalar_exact_board_observed_rvc_fp_store_first_translation_trap_input i s mem \/
  scalar_exact_board_observed_fp_translated_aligned_store_physical_trap_input i s mem \/
  scalar_exact_board_observed_rvc_fp_translated_aligned_store_physical_trap_input i s mem \/
  scalar_exact_board_observed_fp_bare_aligned_store_physical_trap_input i s mem \/
  scalar_exact_board_observed_rvc_fp_bare_aligned_store_physical_trap_input i s mem.

Theorem scalar_exact_board_observed_ram_store_repair_matcher initial_ram disk sectors :
  @scalar_exact_board_cache_repairable_matcher SailFloatOps initial_ram disk sectors
    (scalar_exact_board_observed_ram_store_repair_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hinv Hpmm Hadmit Hrun.
  destruct Hadmit as [Hsingle | Hadmit].
  { exact (scalar_exact_board_integer_or_fp_store_repair_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinv Hpmm Hsingle Hrun). }
  destruct Hadmit as [Hstack | Hadmit].
  { exact (scalar_exact_board_observed_single_range_fsdsp_repair_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinv Hpmm Hstack Hrun). }
  destruct Hadmit as [Hcompressed | Hadmit].
  { exact (scalar_exact_board_observed_single_range_fsd_repair_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinv Hpmm Hcompressed Hrun). }
  destruct Hadmit as [Hcompressed_split | Hadmit].
  { exact (scalar_exact_board_observed_split_compressed_fp_store_repair_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinv Hpmm Hcompressed_split Hrun). }
  destruct Hadmit as [Hmisaligned | Hadmit].
  { exact (scalar_exact_board_observed_fp_misaligned_store_repair_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinv Hpmm Hmisaligned Hrun). }
  destruct Hadmit as [Hsplit | Hadmit].
  { exact (scalar_exact_board_observed_fp_split_store_repair_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinv Hpmm Hsplit Hrun). }
  destruct Hadmit as [Htrap | Hadmit].
  { exact (scalar_exact_board_observed_fp_split_store_high_translation_trap_repair_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinv Hpmm Htrap Hrun). }
  destruct Hadmit as [Hrvc_trap | Hadmit].
  { exact (scalar_exact_board_observed_rvc_fp_split_store_high_translation_trap_repair_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinv Hpmm Hrvc_trap Hrun). }
  destruct Hadmit as [Hphysical | Hadmit].
  { exact (scalar_exact_board_observed_fp_split_store_high_physical_trap_repair_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinv Hpmm Hphysical Hrun). }
  destruct Hadmit as [Hrvc_physical | Hadmit].
  { exact (scalar_exact_board_observed_rvc_fp_split_store_high_physical_trap_repair_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinv Hpmm Hrvc_physical Hrun). }
  destruct Hadmit as [Hfirst | Hadmit].
  { exact (scalar_exact_board_typed_matcher_with_cache_repair initial_ram disk sectors _
      (scalar_exact_board_observed_fp_misaligned_store_first_physical_trap_matcher initial_ram disk sectors)
      i sys h s waiting final final_mem trace Hinv Hpmm Hfirst Hrun). }
  destruct Hadmit as [Hrvc_singleton | Hadmit].
  { exact (scalar_exact_board_typed_matcher_with_cache_repair initial_ram disk sectors _
      (scalar_exact_board_observed_rvc_fp_singleton_store_physical_trap_matcher initial_ram disk sectors)
      i sys h s waiting final final_mem trace Hinv Hpmm Hrvc_singleton Hrun). }
  destruct Hadmit as [Hrvc_split_low | Hadmit].
  { exact (scalar_exact_board_typed_matcher_with_cache_repair initial_ram disk sectors _
      (scalar_exact_board_observed_rvc_fp_split_store_low_physical_trap_matcher initial_ram disk sectors)
      i sys h s waiting final final_mem trace Hinv Hpmm Hrvc_split_low Hrun). }
  destruct Hadmit as [Hfirst_translation | Hadmit].
  { exact (scalar_exact_board_typed_matcher_with_cache_repair initial_ram disk sectors _
      (scalar_exact_board_observed_fp_store_first_translation_trap_matcher initial_ram disk sectors)
      i sys h s waiting final final_mem trace Hinv Hpmm Hfirst_translation Hrun). }
  destruct Hadmit as [Hrvc_first_translation | Hadmit].
  { exact (scalar_exact_board_typed_matcher_with_cache_repair initial_ram disk sectors _
      (scalar_exact_board_observed_rvc_fp_store_first_translation_trap_matcher initial_ram disk sectors)
      i sys h s waiting final final_mem trace Hinv Hpmm Hrvc_first_translation Hrun). }
  destruct Hadmit as [Htranslated | Hadmit].
  { exact (scalar_exact_board_typed_matcher_with_cache_repair initial_ram disk sectors _
      (scalar_exact_board_observed_fp_translated_aligned_store_physical_trap_matcher initial_ram disk sectors)
      i sys h s waiting final final_mem trace Hinv Hpmm Htranslated Hrun). }
  destruct Hadmit as [Hrvc_translated | Hadmit].
  { exact (scalar_exact_board_typed_matcher_with_cache_repair initial_ram disk sectors _
      (scalar_exact_board_observed_rvc_fp_translated_aligned_store_physical_trap_matcher initial_ram disk sectors)
      i sys h s waiting final final_mem trace Hinv Hpmm Hrvc_translated Hrun). }
  destruct Hadmit as [Hbare | Hadmit].
  { exact (scalar_exact_board_typed_matcher_with_cache_repair initial_ram disk sectors _
      (scalar_exact_board_observed_fp_bare_aligned_store_physical_trap_matcher initial_ram disk sectors)
      i sys h s waiting final final_mem trace Hinv Hpmm Hbare Hrun). }
  rename Hadmit into Hrvc_bare.
  exact (scalar_exact_board_typed_matcher_with_cache_repair initial_ram disk sectors _
      (scalar_exact_board_observed_rvc_fp_bare_aligned_store_physical_trap_matcher initial_ram disk sectors)
      i sys h s waiting final final_mem trace Hinv Hpmm Hrvc_bare Hrun).
Qed.
