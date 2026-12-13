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

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMidelegWrite.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMedelegWrite.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMidelegModify.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMedelegModify.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRawObservedBaseRamRetirementSchedule.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMieWrite.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedBaseDataFaultOutcome.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMieModify.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMachineSieRead.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedBaseClintWideLoad.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedBaseClintWordLoad.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedClintSplitWindow
  ScalarAccessBoardExactPmaClintSplitWindowOutcome.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedCompressedClintSplitWindow
  ScalarAccessBoardExactPmaCompressedClintSplitWindowOutcome.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedSieWrite.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedSieModify.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMachineMisaRead.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMachineMisaCsrPointwise.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMachineMstatusRead.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMachineSstatusRead.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMachineCounterenRead.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMachineSatpRead.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedSatpWrite.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedSatpModify.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMachineSenvcfgRead.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMachineStimecmpRead.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedSupervisorStimecmpRead.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedSupervisorStimecmpFault.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedCounterenFetch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedCounterenWrite.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedStimecmpWrite.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedStimecmpModify.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedSenvcfgWrite.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMenvcfgFetch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMenvcfgWrite.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMachineMenvcfgRead.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMachineMcountinhibitRead.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMachineCounterRead.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedUserCounterWriteFault.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedPrivCounterFault.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedPmpaddr0WriteFetch ScalarAccessBoardExactPmaObservedPmpaddr0Write.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedUserCounterReadFetch ScalarAccessBoardExactPmaObservedUserCounterRead ScalarAccessBoardExactPmaObservedUserCounterFault ScalarAccessBoardExactPmaObservedMachineUserCounterRead.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedCounterWriteFetch ScalarAccessBoardExactPmaObservedMachineCounterWrite ScalarAccessBoardExactPmaObservedMachineCounterModifyFetch ScalarAccessBoardExactPmaObservedMachineCounterModify.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMcountinhibitWriteFetch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMcountinhibitWrite.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMcountinhibitModifyFetch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMcountinhibitModify.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedStatusFetch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedStatusWrite.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedStatusModifyFetch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedStatusModify.

Open Scope Z_scope.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaObservedTrapValueModify
  ScalarAccessBoardExactPmaObservedEpcWrite
  ScalarAccessBoardExactPmaObservedEpcModify
  ScalarAccessBoardExactPmaObservedSsScratch
  ScalarAccessBoardExactPmaObservedMscratchAll
  ScalarAccessBoardExactPmaObservedCompressedTimerLoad
  ScalarAccessBoardExactPmaCompressedTimerLoadOutcome
  ScalarAccessBoardExactPmaObservedCompressedTimerStore
  ScalarAccessBoardExactPmaCompressedTimerStoreOutcome
  ScalarAccessBoardExactPmaObservedCompressedTimerWordStore
  ScalarAccessBoardExactPmaCompressedTimerWordStoreOutcome
  ScalarAccessBoardExactPmaObservedCompressedMsipStore
  ScalarAccessBoardExactPmaCompressedMsipStoreOutcome
  ScalarAccessBoardExactPmaObservedCompressedMsipWordStore
  ScalarAccessBoardExactPmaCompressedMsipWordStoreOutcome
  ScalarAccessBoardExactPmaObservedCompressedClintWordLoad
  ScalarAccessBoardExactPmaCompressedClintWordLoadOutcome
  ScalarAccessBoardExactPmaObservedMarchidRead
  ScalarAccessBoardExactPmaObservedMachineInfoRead
  ScalarAccessBoardExactPmaObservedMachineTrapCsrRead
  ScalarAccessBoardExactPmaRawCompressedBareStoreFaultSchedule
  ScalarAccessBoardExactPmaRawCompressedPagedSingletonStorePhysicalFaultSchedule
  ScalarAccessBoardExactPmaRawCompressedSplitStoreAccessFaultSchedule
  ScalarAccessBoardExactPmaRawCompressedStoreFaultSchedule
  ScalarAccessBoardExactPmaRawCompressedMisalignedStoreRetirementSchedule
  ScalarAccessBoardExactPmaRawCompressedSplitStorePageFaultSchedule
  ScalarAccessBoardExactPmaRawCompressedSplitStorePageFaultFromActualSchedule
  ScalarAccessBoardExactPmaRawCompressedSingletonStorePageFaultFromActualSchedule
  ScalarAccessBoardExactPmaRawCompressedLoadFaultFromActualSchedule.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedTvecWrite.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedMhartidRead.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedTvecModify.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRawCompressedStorePageFaultFromActualSchedule.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedPmpaddrIndexedWrite
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedPmpcfgWriteFetch ScalarAccessBoardExactPmaObservedPmpcfgWrite.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedPmpcfgModifyFetch ScalarAccessBoardExactPmaObservedPmpcfgModify.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedPmpaddrIndexedModify.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedPrivPmpFault.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedUnimplementedPmpFault.

Section ExactLabelledMemoryCsrReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Definition scalar_exact_board_labelled_memory_csr_active_input i s mem : Prop :=
  scalar_exact_board_observed_illegal_unimplemented_pmp_input i s mem \/
  scalar_exact_board_observed_illegal_priv_pmp_input i s mem \/
  scalar_exact_board_observed_machine_pmpaddr_modify_input i s mem \/
  scalar_exact_board_observed_machine_pmpcfg_modify_input i s mem \/
  scalar_exact_board_observed_machine_pmpcfg_csrrw_input i s mem \/
  scalar_exact_board_observed_machine_pmpaddr_csrrw_input i s mem \/
  scalar_exact_board_observed_machine_pmpaddr0_csrrw_input i s mem \/
  scalar_exact_board_observed_illegal_priv_counter_read_input i s mem \/
  scalar_exact_board_observed_illegal_user_counter_write_input i s mem \/
  scalar_exact_board_observed_user_counter_read_input i s mem \/
  scalar_exact_board_observed_illegal_user_counter_read_input i s mem \/
  scalar_exact_board_observed_machine_user_counter_read_input i s mem \/
  scalar_exact_board_observed_machine_counter_csrrw_input i s mem \/
  scalar_exact_board_observed_machine_counter_modify_input i s mem \/
  scalar_exact_board_observed_machine_mcountinhibit_modify_input i s mem \/
  scalar_exact_board_observed_machine_counter_read_input i s mem \/
  scalar_exact_board_observed_machine_mcountinhibit_csrrw_input i s mem \/
  scalar_exact_board_observed_machine_mcountinhibit_read_input i s mem \/
  scalar_exact_board_observed_machine_status_modify_input i s mem \/
  scalar_exact_board_observed_machine_status_csrrw_input i s mem \/
  scalar_exact_board_observed_machine_menvcfg_read_input i s mem \/
  scalar_exact_board_observed_machine_counteren_write_input i s mem \/
  scalar_exact_board_observed_illegal_stimecmp_read_input i s mem \/
  scalar_exact_board_observed_supervisor_stimecmp_read_input i s mem \/
  scalar_exact_board_observed_stimecmp_write_input i s mem \/
  scalar_exact_board_observed_stimecmp_modify_input i s mem \/
  scalar_exact_board_observed_machine_stimecmp_read_input i s mem \/
  scalar_exact_board_observed_machine_senvcfg_read_input i s mem \/
  scalar_exact_board_observed_satp_modify_input i s mem \/
  scalar_exact_board_observed_satp_write_input i s mem \/
  scalar_exact_board_observed_machine_satp_read_input i s mem \/
  scalar_exact_board_observed_machine_counteren_read_input i s mem \/
  scalar_exact_board_observed_machine_sstatus_read_input i s mem \/
  scalar_exact_board_observed_machine_mstatus_read_input i s mem \/
  scalar_exact_board_observed_misa_csr_input i s mem \/
  scalar_exact_board_observed_machine_misa_read_input i s mem \/
  scalar_exact_board_observed_sie_modify_input i s mem \/
  scalar_exact_board_observed_sie_write_input i s mem \/
  scalar_exact_board_observed_machine_sie_read_input i s mem \/
  scalar_exact_board_observed_mie_modify_input i s mem \/
  scalar_exact_board_observed_base_data_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_mie_write_input i s mem \/
  scalar_exact_board_observed_base_ram_retirement_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_medeleg_modify_input i s mem \/
  scalar_exact_board_observed_mideleg_modify_input i s mem \/
  scalar_exact_board_observed_medeleg_write_input i s mem \/
  scalar_exact_board_observed_mideleg_write_input i s mem \/
  scalar_exact_board_observed_compressed_misaligned_store_retirement_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_store_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_split_store_access_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_paged_singleton_store_physical_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_bare_store_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_machine_trap_csr_read_input i s mem \/
  scalar_exact_board_observed_mvendorid_read_input i s mem \/
  scalar_exact_board_observed_mimpid_read_input i s mem \/
  scalar_exact_board_observed_mconfigptr_read_input i s mem \/
  scalar_exact_board_observed_marchid_read_input i s mem \/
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
    [Hillegal_unimplemented_pmp | [Hillegal_priv_pmp | [Hmachine_pmpaddr_modify | [Hmachine_pmpcfg_modify | [Hmachine_pmpcfg_csrrw | [Hmachine_pmpaddr_csrrw | [Hmachine_pmpaddr0_csrrw | [Hillegal_priv_counter_read | [Hillegal_user_counter_write | [Huser_counter_read | [Hillegal_user_counter_read | [Hmachine_user_counter_read | [Hmachine_counter_csrrw | [Hmachine_counter_modify | [Hmachine_mcountinhibit_modify | [Hmachine_counter_read | [Hmachine_mcountinhibit_write | [Hmachine_mcountinhibit_read | [Hmachine_status_modify | [Hmachine_status_csrrw | [Hmachine_menvcfg_read | [Hmachine_counteren_write | [Hillegal_stimecmp_read | [Hsupervisor_stimecmp_read | [Hstimecmp_write | [Hstimecmp_modify | [Hmachine_stimecmp_read | [Hmachine_senvcfg_read | [Hsatp_modify | [Hsatp | [Hmachine_satp_read | [Hmachine_counteren_read | [Hmachine_sstatus_read | [Hmachine_mstatus_read | [Hmisa_csr | [Hmachine_misa_read | [Hsie_modify | [Hsie | [Hmachine_sie_read | [Hmie_modify | [Hbase_data_fault | [Hmie | [Hbase_ram | [Hmedeleg_modify | [Hmideleg_modify | [Hmedeleg | [Hmideleg | [Hmisaligned_store_retires | [Hstore_fault_computed | [Hsplit_store_fault | [Hpaged_store_fault | [Hbare_store_fault | [Hmachine_trap_csr | [Hmvendorid | [Hmimpid | [Hmconfigptr | [Hmarchid | [Htvec | [Hmhartid | [Htvec_modify | [Hstore_fault | [Hprevious | [Hbare | [Hcause | [Hram | [Hread | [Hextraread |
     [Hsingleton | [Hsoftware | [Hcsr_immediate | [Hsplit | [Hsplit_low | [Hsplit_page |
      [Hstore_protection | [Hcause_modify | [Hactual_page | [Hactual_store | [Hstore_translation | [Hactual_load_fault | [Hstore_split_low | [Hpaged_load_fault | [Htrap_value | [Hcnop | [Hbare_load_fault | [Hstore_split_high | [Htrap_value_modify | [Hcompressed_load_fault | [Hepc_write | [Hepc_modify | [Hstore_split_page_fault | [Hstore_split_page_fault_actual | [Hstore_singleton_page_fault_actual | [Hsscratch | Hmscratch]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]] Hrun.
  - exact (scalar_exact_board_observed_illegal_unimplemented_pmp_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hillegal_unimplemented_pmp Hrun).
  - exact (scalar_exact_board_observed_illegal_priv_pmp_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hillegal_priv_pmp Hrun).
  - exact (scalar_exact_board_observed_machine_pmpaddr_modify_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmachine_pmpaddr_modify Hrun).
  - exact (scalar_exact_board_observed_machine_pmpcfg_modify_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmachine_pmpcfg_modify Hrun).
  - exact (scalar_exact_board_observed_machine_pmpcfg_csrrw_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmachine_pmpcfg_csrrw Hrun).
  - exact (scalar_exact_board_observed_machine_pmpaddr_csrrw_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmachine_pmpaddr_csrrw Hrun).
  - exact (scalar_exact_board_observed_machine_pmpaddr0_csrrw_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmachine_pmpaddr0_csrrw Hrun).
  - exact (scalar_exact_board_observed_illegal_priv_counter_read_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hillegal_priv_counter_read Hrun).
  - exact (scalar_exact_board_observed_illegal_user_counter_write_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hillegal_user_counter_write Hrun).
  - exact (scalar_exact_board_observed_user_counter_read_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Huser_counter_read Hrun).
  - exact (scalar_exact_board_observed_illegal_user_counter_read_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hillegal_user_counter_read Hrun).
  - exact (scalar_exact_board_observed_machine_user_counter_read_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmachine_user_counter_read Hrun).
  - exact (scalar_exact_board_observed_machine_counter_csrrw_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmachine_counter_csrrw Hrun).
  - exact (scalar_exact_board_observed_machine_counter_modify_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmachine_counter_modify Hrun).
  - exact (scalar_exact_board_observed_machine_mcountinhibit_modify_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmachine_mcountinhibit_modify Hrun).
  - exact (scalar_exact_board_observed_machine_counter_read_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmachine_counter_read Hrun).
  - exact (scalar_exact_board_observed_machine_mcountinhibit_csrrw_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmachine_mcountinhibit_write Hrun).
  - exact (scalar_exact_board_observed_machine_mcountinhibit_read_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmachine_mcountinhibit_read Hrun).
  - exact (scalar_exact_board_observed_machine_status_modify_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmachine_status_modify Hrun).
  - exact (scalar_exact_board_observed_machine_status_csrrw_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmachine_status_csrrw Hrun).
  - exact (scalar_exact_board_observed_machine_menvcfg_read_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmachine_menvcfg_read Hrun).
  - exact (scalar_exact_board_observed_machine_counteren_write_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmachine_counteren_write Hrun).
  - exact (scalar_exact_board_observed_illegal_stimecmp_read_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hillegal_stimecmp_read Hrun).
  - exact (scalar_exact_board_observed_supervisor_stimecmp_read_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hsupervisor_stimecmp_read Hrun).
  - exact (scalar_exact_board_observed_stimecmp_write_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hstimecmp_write Hrun).
  - exact (scalar_exact_board_observed_stimecmp_modify_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hstimecmp_modify Hrun).
  - exact (scalar_exact_board_observed_machine_stimecmp_read_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmachine_stimecmp_read Hrun).
  - exact (scalar_exact_board_observed_machine_senvcfg_read_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmachine_senvcfg_read Hrun).
  - exact (scalar_exact_board_observed_satp_modify_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hsatp_modify Hrun).
  - exact (scalar_exact_board_observed_satp_write_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hsatp Hrun).
  - exact (scalar_exact_board_observed_machine_satp_read_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmachine_satp_read Hrun).
  - exact (scalar_exact_board_observed_machine_counteren_read_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmachine_counteren_read Hrun).
  - exact (scalar_exact_board_observed_machine_sstatus_read_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmachine_sstatus_read Hrun).
  - exact (scalar_exact_board_observed_machine_mstatus_read_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmachine_mstatus_read Hrun).
  - exact (scalar_exact_board_observed_misa_csr_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmisa_csr Hrun).
  - exact (scalar_exact_board_observed_machine_misa_read_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmachine_misa_read Hrun).
  - exact (scalar_exact_board_observed_sie_modify_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hsie_modify Hrun).
  - exact (scalar_exact_board_observed_sie_write_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hsie Hrun).
  - exact (scalar_exact_board_observed_machine_sie_read_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmachine_sie_read Hrun).
  - exact (scalar_exact_board_observed_mie_modify_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmie_modify Hrun).
  - exact (scalar_exact_board_observed_base_data_fault_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hbase_data_fault Hrun).
  - exact (scalar_exact_board_observed_mie_write_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmie Hrun).
  - exact (scalar_exact_board_observed_base_ram_retirement_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hbase_ram Hrun).
  - exact (scalar_exact_board_observed_medeleg_modify_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmedeleg_modify Hrun).
  - exact (scalar_exact_board_observed_mideleg_modify_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmideleg_modify Hrun).
  - exact (scalar_exact_board_observed_medeleg_write_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmedeleg Hrun).
  - exact (scalar_exact_board_observed_mideleg_write_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmideleg Hrun).
  - exact (scalar_exact_board_observed_compressed_misaligned_store_retirement_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmisaligned_store_retires Hrun).
  - exact (scalar_exact_board_observed_compressed_store_fault_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hstore_fault_computed Hrun).
  - exact (scalar_exact_board_observed_compressed_split_store_access_fault_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hsplit_store_fault Hrun).
  - exact (scalar_exact_board_observed_compressed_paged_singleton_store_physical_fault_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hpaged_store_fault Hrun).
  - exact (scalar_exact_board_observed_compressed_bare_store_fault_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hbare_store_fault Hrun).
  - exact (scalar_exact_board_observed_machine_trap_csr_read_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmachine_trap_csr Hrun).
  - exact (scalar_exact_board_observed_mvendorid_read_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmvendorid Hrun).
  - exact (scalar_exact_board_observed_mimpid_read_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmimpid Hrun).
  - exact (scalar_exact_board_observed_mconfigptr_read_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmconfigptr Hrun).
  - exact (scalar_exact_board_observed_marchid_read_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmarchid Hrun).
  - exact (scalar_exact_board_observed_tvec_write_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Htvec Hrun).
  - exact (scalar_exact_board_observed_mhartid_read_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hmhartid Hrun).
  - exact (scalar_exact_board_observed_tvec_modify_ram_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Htvec_modify Hrun).
  - exact (scalar_exact_board_observed_compressed_store_page_fault_from_actual_ram_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hpmm Hstore_fault Hrun).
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
  scalar_exact_board_observed_base_clint_w4_load_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_base_clint_w8_load_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_outcome_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_w8_clint_load_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_w8_timer_store_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_w4_timer_store_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_w8_msip0_store_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_msip0_word_store_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_w4_clint_load_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_split_window_load_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_split_window_store_fault_input initial_ram disk sectors i s mem \/
  (exists addr chunk, scalar_exact_board_observed_compressed_clint_split_window_load_fault_input
    initial_ram disk sectors addr chunk i s mem) \/
  (exists addr chunk, scalar_exact_board_observed_compressed_clint_split_window_store_fault_input
    initial_ram disk sectors addr chunk i s mem).

Theorem scalar_exact_board_labelled_memory_csr_device_matcher :
  scalar_exact_board_timer_outcome_matcher initial_ram disk sectors
    scalar_exact_board_labelled_memory_csr_device_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant [Hbase_word | [Hbase_wide | [Hclint | [Hcompressed | [Hcompressed_store | [Hcompressed_word_store | [Hcompressed_msip_store | [Hcompressed_msip_word_store | [Hcompressed_word_load | [Hsplit_load | [Hsplit_store | [(split_addr & split_chunk & Hcompressed_split_load) | (split_addr & split_chunk & Hcompressed_split_store)]]]]]]]]]]]] Hrun.
  - exact (scalar_exact_board_observed_base_clint_w4_load_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hbase_word Hrun).
  - exact (scalar_exact_board_observed_base_clint_w8_load_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hbase_wide Hrun).
  - exact (scalar_exact_board_observed_clint_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hclint Hrun).
  - exact (scalar_exact_board_observed_compressed_w8_clint_load_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hcompressed Hrun).
  - exact (scalar_exact_board_observed_compressed_w8_timer_store_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hcompressed_store Hrun).
  - exact (scalar_exact_board_observed_compressed_w4_timer_store_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hcompressed_word_store Hrun).
  - exact (scalar_exact_board_observed_compressed_w8_msip0_store_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hcompressed_msip_store Hrun).
  - exact (scalar_exact_board_observed_compressed_msip0_word_store_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hcompressed_msip_word_store Hrun).
  - exact (scalar_exact_board_observed_compressed_w4_clint_load_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hcompressed_word_load Hrun).
  - exact (scalar_exact_board_observed_clint_split_window_load_fault_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hsplit_load Hrun).
  - exact (scalar_exact_board_observed_clint_split_window_store_fault_outcome_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hsplit_store Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_split_window_load_fault_outcome_matcher
      initial_ram disk sectors split_addr split_chunk i sys h s waiting final final_mem trace
      Hinvariant Hcompressed_split_load Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_split_window_store_fault_outcome_matcher
      initial_ram disk sectors split_addr split_chunk i sys h s waiting final final_mem trace
      Hinvariant Hcompressed_split_store Hrun).
Qed.

Definition scalar_exact_board_labelled_memory_csr_input i s mem : Prop :=
  (scalar_exact_board_before_instruction_admissible_for initial_ram disk sectors
    scalar_exact_board_labelled_memory_csr_active_input i s mem \/
   scalar_exact_board_labelled_memory_csr_device_input i s mem) \/
  scalar_exact_board_observed_senvcfg_write_input i s mem \/
  scalar_exact_board_observed_machine_menvcfg_update_input i s mem.

Theorem scalar_exact_board_labelled_memory_csr_matcher :
  scalar_exact_board_data_outcome_matcher initial_ram disk sectors
    scalar_exact_board_labelled_memory_csr_input.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary
    [Hprevious | [Hsenvcfg | Hmenvcfg]] Hrun.
  - exact (scalar_exact_board_ram_timer_data_outcome_matcher initial_ram disk sectors _ _
      (scalar_exact_board_labelled_before_instruction_matcher initial_ram disk sectors
        scalar_exact_board_labelled_memory_csr_active_input
        scalar_exact_board_labelled_memory_csr_active_matcher)
      scalar_exact_board_labelled_memory_csr_device_matcher
      i sys h s waiting final final_mem trace Hboundary Hprevious Hrun).
  - destruct (scalar_exact_board_observed_senvcfg_write_round
      initial_ram disk sectors i sys h s waiting final final_mem trace
      Hboundary Hsenvcfg Hrun) as (sys1 & h1 & observation & Hmem & Hsource & Hobserved & Hclock & Hnext).
    exists sys1, h1, observation, None.
    exact (conj Hmem (conj Hnext (ScalarDataOutcomeNoDevice initial_ram disk sectors
      i sys h s waiting sys1 h1 final trace observation Hsource Hobserved Hclock))).
  - destruct (scalar_exact_board_observed_machine_menvcfg_update_round
      initial_ram disk sectors i sys h s waiting final final_mem trace
      Hboundary Hmenvcfg Hrun) as (sys1 & h1 & observation & Hmem & Hsource & Hobserved & Hclock & Hnext).
    exists sys1, h1, observation, None.
    exact (conj Hmem (conj Hnext (ScalarDataOutcomeNoDevice initial_ram disk sectors
      i sys h s waiting sys1 h1 final trace observation Hsource Hobserved Hclock))).
Qed.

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
  destruct (scalar_exact_board_replay_data_outcome_schedule_from_reset_with_matcher
    initial_ram disk sectors scalar_exact_board_labelled_memory_csr_input
    inputs boundaries sf memf scalar_exact_board_labelled_memory_csr_matcher
    Hschedule) as (sysf & hf & observations & Hreplay & Hrelaxed & Hboundary & Hmemory).
  exists sysf, hf, observations. split; [exact Hreplay|]. split; [|exact (conj Hrelaxed (conj Hboundary Hmemory))].
  exact (scalar_exact_board_data_outcome_schedule_projects_outcomes initial_ram disk sectors
    sys0 h0 s0 inputs boundaries observations sysf hf Hreplay).
Qed.

Theorem scalar_exact_board_replay_labelled_memory_csr_from_reset_with_pmp_slot16_trace
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle
    (fun i s mem => scalar_pmp_slot16_not_tor_locked s ->
      scalar_exact_board_labelled_memory_csr_input i s mem)
    s0 (board_memory sys0) inputs boundaries sf memf ->
  Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) boundaries ->
  exists sysf hf observations,
    scalar_exact_board_data_outcome_schedule initial_ram disk sectors sys0 h0 s0
      inputs boundaries observations sysf hf /\
    sail_schedule_outcomes handle s0 (board_memory sys0) inputs boundaries
      (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule Hsafe.
  apply scalar_exact_board_replay_labelled_memory_csr_from_reset.
  eapply scalar_exact_board_schedule_discharge_pmp_slot16; [exact Hschedule|exact Hsafe|].
  apply scalar_pmp_slot16_not_tor_locked_exact_board_reset.
Qed.

End ExactLabelledMemoryCsrReplay.
