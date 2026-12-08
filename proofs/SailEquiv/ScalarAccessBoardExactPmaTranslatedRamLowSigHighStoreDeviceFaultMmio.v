(** * Ordered MMIO replay of translated stores with a committed RAM fragment and a rejected high SIG store *)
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
  ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreDeviceFaultReplay
  ScalarAccessBoardClockSchedule ScalarAccessBoardBoundaryComposition
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreDeviceFaultObserved
  ScalarAccessBoardExactPmaCompressedTranslatedRamLowSigHighStoreDeviceFaultObserved.

Import ListNotations.
Open Scope Z_scope.

Section TranslatedRamLowSigStoreDeviceFaultMmio.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Theorem scalar_exact_board_translated_ram_low_sig_high_store_device_fault_mmio_matcher :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (scalar_exact_board_translated_ram_low_sig_high_store_device_fault_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting s' mem' trace Hboundary [Hinput | Hinput] Hrun.
  - destruct (scalar_exact_board_observed_translated_ram_low_sig_high_store_device_fault
      initial_ram disk sectors i sys h s waiting s' mem' trace Hboundary Hinput Hrun)
      as (sys' & h' & obs & chunk & payload & fault & ram' & Hmem & Hnext & Hsource &
          Hsys & Hchunk & Hprojection & Houtcome & Hobs & Hclock & after_store & Hstep).
    exists sys', h', obs. split; [exact Hmem|]. split; [exact Hnext|].
    eapply ScalarMmioTraceStoreFault with
      (prefix := []) (fault := scalar_board_sig_version_write_pa_focused)
      (width := chunk) (value := mmio_store_word chunk payload) (tval := fault) (after_store := after_store).
    + exact Hstep.
    + constructor.
    + exact Hprojection.
    + exact Houtcome.
    + now rewrite Houtcome.
    + exact Hclock.
  - destruct (scalar_exact_board_observed_compressed_translated_ram_low_sig_high_store_device_fault
      initial_ram disk sectors i sys h s waiting s' mem' trace Hboundary Hinput Hrun)
      as (sys' & h' & obs & chunk & payload & fault & ram' & Hmem & Hnext & Hsource &
          Hsys & Hchunk & Hprojection & Houtcome & Hobs & Hclock & after_store & Hstep).
    exists sys', h', obs. split; [exact Hmem|]. split; [exact Hnext|].
    eapply ScalarMmioTraceStoreFault with
      (prefix := []) (fault := scalar_board_sig_version_write_pa_focused)
      (width := chunk) (value := mmio_store_word chunk payload) (tval := fault) (after_store := after_store).
    + exact Hstep.
    + constructor.
    + exact Hprojection.
    + exact Houtcome.
    + now rewrite Houtcome.
    + exact Hclock.
Qed.

End TranslatedRamLowSigStoreDeviceFaultMmio.
