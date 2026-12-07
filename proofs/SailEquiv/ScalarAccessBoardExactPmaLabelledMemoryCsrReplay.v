(** * Replay exact compressed memory and CSR observations from reset *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailMacro SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  SeqMacroOutcome ScheduledOutcomeUniqueness DirectRelaxedBoard
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaBeforeInstructionReplay
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaLabelledBeforeInstruction
  ScalarAccessBoardExactPmaDataOutcomeSchedule ScalarAccessBoardExactPmaTimerOutcome
  ScalarAccessBoardExactPmaLabelledExtendedReplay
  ScalarAccessBoardExactPmaRawCompressedLoadBarePhysicalTrapSchedule
  ScalarAccessBoardExactPmaObservedCauseWrite
  ScalarAccessBoardExactPmaRawCompressedRamLoadRetirementSchedule
  ScalarAccessBoardExactPmaObservedCauseRead
  ScalarAccessBoardExactPmaObservedExtraCauseRead
  ScalarAccessBoardExactPmaRawCompressedSingletonLoadTranslationTrapSchedule
  ScalarAccessBoardExactPmaObservedSoftwareTrapDerivedLabel
  ScalarAccessBoardExactPmaObservedCauseImmediateWrite
  ScalarAccessBoardExactPmaRawCompressedSplitLoadHighTranslationTrapSchedule
  ScalarAccessBoardExactPmaRawCompressedSplitLoadLowTranslationTrapSchedule
  ScalarAccessBoardExactPmaRawCompressedSplitLoadPageFaultSchedule
  ScalarAccessBoardExactPmaRawCompressedStoreBarePhysicalTrapSchedule
  ScalarAccessBoardExactPmaObservedCauseModify
  ScalarAccessBoardExactPmaRawCompressedSplitLoadPageFaultFromActualSchedule
  ScalarAccessBoardExactPmaRawCompressedStoreBareSourceFaultSchedule
  ScalarAccessBoardExactPmaRawCompressedSingletonStoreTranslationTrapSchedule
  ScalarAccessBoardExactPmaRawCompressedSplitLoadFaultFromActualSchedule
  ScalarAccessBoardExactPmaRawCompressedSplitStoreLowTranslationTrapSchedule
  ScalarAccessBoardExactPmaRawCompressedPagedLoadFaultFromActualSchedule
  ScalarAccessBoardExactPmaObservedTrapValueWrite
  ScalarAccessBoardExactPmaObservedCNop
  ScalarAccessBoardExactPmaRawCompressedBareSingletonLoadFaultFromActualSchedule
  ScalarAccessBoardExactPmaRawCompressedSplitStoreHighTranslationTrapSchedule.

Open Scope Z_scope.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaObservedTrapValueModify
  ScalarAccessBoardExactPmaObservedEpcWrite
  ScalarAccessBoardExactPmaObservedEpcModify
  ScalarAccessBoardExactPmaObservedSsScratch
  ScalarAccessBoardExactPmaObservedMscratchAll
  ScalarAccessBoardExactPmaObservedCompressedTimerLoad
  ScalarAccessBoardExactPmaCompressedTimerLoadOutcome
  ScalarAccessBoardExactPmaRawCompressedSplitStorePageFaultSchedule
  ScalarAccessBoardExactPmaRawCompressedSplitStorePageFaultFromActualSchedule
  ScalarAccessBoardExactPmaRawCompressedSingletonStorePageFaultFromActualSchedule
  ScalarAccessBoardExactPmaRawCompressedLoadFaultFromActualSchedule.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedTvecWrite.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMhartidRead.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedTvecModify.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRawCompressedStorePageFaultFromActualSchedule.

Section ExactLabelledMemoryCsrReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Definition scalar_exact_board_labelled_memory_csr_active_input i s mem : Prop :=
  scalar_exact_board_observed_tvec_write_input i s mem \/
  scalar_exact_board_observed_mhartid_read_input i s mem \/
  scalar_exact_board_observed_tvec_modify_input i s mem \/
  scalar_exact_board_observed_compressed_store_page_fault_from_actual_ram_input initial_ram disk sectors i s mem \/
  scalar_exact_board_labelled_extended_active_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_load_bare_physical_trap_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_cause_write_input i s mem \/
  scalar_exact_board_observed_compressed_ram_load_retirement_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_cause_zero_read_input i s mem \/
  scalar_exact_board_observed_cause_extra_zero_read_input i s mem \/
  scalar_exact_board_observed_compressed_singleton_load_translation_trap_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_software_trap_weak_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_cause_immediate_write_input i s mem \/
  scalar_exact_board_observed_compressed_split_load_high_translation_trap_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_split_load_low_translation_trap_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_split_load_page_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_store_bare_physical_trap_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_cause_nonzero_modify_arbitrary_rd_input i s mem \/
  scalar_exact_board_observed_compressed_split_load_page_fault_ram_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_store_bare_source_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_singleton_store_translation_trap_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_split_load_fault_ram_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_split_store_low_translation_trap_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_paged_load_fault_ram_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_trap_value_write_input i s mem \/
  scalar_exact_board_observed_c_nop_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_bare_load_fault_ram_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_split_store_high_translation_trap_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_trap_value_modify_input i s mem \/
  scalar_exact_board_observed_compressed_load_fault_ram_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_epc_write_input i s mem \/
  scalar_exact_board_observed_epc_modify_input i s mem \/
  scalar_exact_board_observed_compressed_split_store_page_fault_ram_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_split_store_page_fault_from_actual_ram_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_singleton_store_page_fault_from_actual_ram_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_sscratch_input i s mem \/
  scalar_exact_board_observed_mscratch_all_input i s mem.

Theorem scalar_exact_board_labelled_memory_csr_active_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors scalar_exact_board_labelled_memory_csr_active_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm
    [Hstore_fault | [Htvec_modify | [Hmhartid | [Htvec | [Hprevious | [Hbare | [Hcause | [Hram | [Hread | [Hextraread |
     [Hsingleton | [Hsoftware | [Hcsr_immediate | [Hsplit | [Hsplit_low | [Hsplit_page |
      [Hstore_protection | [Hcause_modify | [Hactual_page | [Hactual_store | [Hstore_translation | [Hactual_load_fault | [Hstore_split_low | [Hpaged_load_fault | [Htrap_value | [Hcnop | [Hbare_load_fault | [Hstore_split_high | [Htrap_value_modify | [Hcompressed_load_fault | [Hepc_write | [Hepc_modify | [Hstore_split_page_fault | [Hstore_split_page_fault_actual | [Hstore_singleton_page_fault_actual | [Hsscratch | Hmscratch]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]] Hrun.
  - exact (scalar_exact_board_observed_compressed_store_page_fault_from_actual_ram_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hstore_fault Hrun).
  - exact (scalar_exact_board_observed_tvec_modify_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Htvec_modify Hrun).
  - exact (scalar_exact_board_observed_mhartid_read_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmhartid Hrun).
  - exact (scalar_exact_board_observed_tvec_write_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Htvec Hrun).
  - exact (scalar_exact_board_labelled_extended_active_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hprevious Hrun).
  - exact (scalar_exact_board_observed_compressed_load_bare_physical_trap_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hbare Hrun).
  - exact (scalar_exact_board_observed_cause_write_ram_outcome_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hcause Hrun).
  - exact (scalar_exact_board_observed_compressed_ram_load_retirement_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hram Hrun).
  - exact (scalar_exact_board_observed_cause_zero_read_ram_outcome_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hread Hrun).
  - exact (scalar_exact_board_observed_cause_extra_zero_read_ram_outcome_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hextraread Hrun).
  - exact (scalar_exact_board_observed_compressed_singleton_load_translation_trap_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hsingleton Hrun).
  - exact (scalar_exact_board_observed_software_trap_weak_input_outcome_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hsoftware Hrun).
  - exact (scalar_exact_board_observed_cause_immediate_write_ram_outcome_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hcsr_immediate Hrun).
  - exact (scalar_exact_board_observed_compressed_split_load_high_translation_trap_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hsplit Hrun).
  - exact (scalar_exact_board_observed_compressed_split_load_low_translation_trap_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hsplit_low Hrun).
  - exact (scalar_exact_board_observed_compressed_split_load_page_fault_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hsplit_page Hrun).
  - exact (scalar_exact_board_observed_compressed_store_bare_physical_trap_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hstore_protection Hrun).
  - exact (scalar_exact_board_observed_cause_nonzero_modify_arbitrary_rd_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hcause_modify Hrun).
  - exact (scalar_exact_board_observed_compressed_split_load_page_fault_ram_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hactual_page Hrun).
  - exact (scalar_exact_board_observed_compressed_store_bare_source_fault_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hactual_store Hrun).
  - exact (scalar_exact_board_observed_compressed_singleton_store_translation_trap_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hstore_translation Hrun).
  - exact (scalar_exact_board_observed_compressed_split_load_fault_ram_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hactual_load_fault Hrun).
  - exact (scalar_exact_board_observed_compressed_split_store_low_translation_trap_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hstore_split_low Hrun).
  - exact (scalar_exact_board_observed_compressed_paged_load_fault_ram_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hpaged_load_fault Hrun).
  - exact (scalar_exact_board_observed_trap_value_write_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Htrap_value Hrun).
  - exact (scalar_exact_board_observed_c_nop_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hcnop Hrun).
  - exact (scalar_exact_board_observed_compressed_bare_load_fault_ram_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hbare_load_fault Hrun).
  - exact (scalar_exact_board_observed_compressed_split_store_high_translation_trap_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hstore_split_high Hrun).
  - exact (scalar_exact_board_observed_trap_value_modify_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Htrap_value_modify Hrun).
  - exact (scalar_exact_board_observed_compressed_load_fault_ram_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hcompressed_load_fault Hrun).
  - exact (scalar_exact_board_observed_epc_write_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hepc_write Hrun).
  - exact (scalar_exact_board_observed_epc_modify_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hepc_modify Hrun).
  - exact (scalar_exact_board_observed_compressed_split_store_page_fault_ram_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hstore_split_page_fault Hrun).
  - exact (scalar_exact_board_observed_compressed_split_store_page_fault_from_actual_ram_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hstore_split_page_fault_actual Hrun).
  - exact (scalar_exact_board_observed_compressed_singleton_store_page_fault_from_actual_ram_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hstore_singleton_page_fault_actual Hrun).
  - exact (scalar_exact_board_observed_sscratch_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hsscratch Hrun).
  - exact (scalar_exact_board_observed_mscratch_all_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmscratch Hrun).
Qed.

Definition scalar_exact_board_labelled_memory_csr_device_input i s mem : Prop :=
  scalar_exact_board_observed_clint_outcome_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_w8_timer_load_input initial_ram disk sectors i s mem.

Theorem scalar_exact_board_labelled_memory_csr_device_matcher :
  scalar_exact_board_timer_outcome_matcher initial_ram disk sectors
    scalar_exact_board_labelled_memory_csr_device_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant [Hclint | Hcompressed] Hrun.
  - exact (scalar_exact_board_observed_clint_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hclint Hrun).
  - exact (scalar_exact_board_observed_compressed_w8_timer_load_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hcompressed Hrun).
Qed.

Definition scalar_exact_board_labelled_memory_csr_input i s mem : Prop :=
  scalar_exact_board_before_instruction_admissible_for initial_ram disk sectors
    scalar_exact_board_labelled_memory_csr_active_input i s mem \/
  scalar_exact_board_labelled_memory_csr_device_input i s mem.

Theorem scalar_exact_board_replay_labelled_memory_csr_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_labelled_memory_csr_input
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_data_outcome_schedule initial_ram disk sectors sys0 h0 s0
      inputs boundaries observations sysf hf /\
    sail_schedule_outcomes handle s0 (board_memory sys0) inputs boundaries
      (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  destruct (scalar_exact_board_replay_data_outcome_schedule_from_reset_with_timer initial_ram disk sectors
    (scalar_exact_board_before_instruction_admissible_for initial_ram disk sectors
      scalar_exact_board_labelled_memory_csr_active_input)
    scalar_exact_board_labelled_memory_csr_device_input
    inputs boundaries sf memf
    (scalar_exact_board_labelled_before_instruction_matcher initial_ram disk sectors
      scalar_exact_board_labelled_memory_csr_active_input
      scalar_exact_board_labelled_memory_csr_active_matcher)
    scalar_exact_board_labelled_memory_csr_device_matcher
    Hschedule) as (sysf & hf & observations & Hreplay & Hrelaxed & Hboundary & Hmemory).
  exists sysf, hf, observations. split; [exact Hreplay|]. split; [|exact (conj Hrelaxed (conj Hboundary Hmemory))].
  exact (scalar_exact_board_data_outcome_schedule_projects_outcomes initial_ram disk sectors
    sys0 h0 s0 inputs boundaries observations sysf hf Hreplay).
Qed.

End ExactLabelledMemoryCsrReplay.
