(** * Exact labelled replay retaining ordered device transactions *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement RamReadAdapter RamWriteAdapter MacroSchedule ScheduledOutcomeUniqueness
  ICacheBoundary DirectRelaxedBoard ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary ScalarAccessBoardClockSchedule
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardMachinePmmLegalize
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaMmioTraceReplay BoardMmioTrace
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessBoardExactPmaLabelledMemoryCsrReplay ScalarAccessBoardExactPmaClintW8PlusFourLoadSource
  ScalarAccessBoardClintWordLoadRoute ScalarAccessBoardExactPmaObservedClintW8PlusFourLoad
  ScalarAccessBoardExactPmaClintW8PlusFourStoreSource ScalarAccessBoardExactPmaClintW8PlusFourStoreRound
  ScalarAccessBoardExactPmaObservedClintW8PlusFourStore
  ScalarAccessBoardExactPmaObservedCompressedClintW8PlusFourStore
  ScalarAccessBoardExactPmaObservedCompressedClintW8PlusFourLoad.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedClintW8FirstWordFault
  ScalarAccessBoardExactPmaClintW8FirstWordFaultMmio.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedCompressedClintW8FirstWordFault
  ScalarAccessBoardExactPmaCompressedClintW8FirstWordFaultMmio.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedClintW8SecondPmpStore
  ScalarAccessBoardExactPmaClintW8SecondPmpStoreMmio.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedClintW8SecondPmpLoad
  ScalarAccessBoardExactPmaClintW8SecondPmpLoadMmio.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedCompressedClintW8SecondPmpLoad
  ScalarAccessBoardExactPmaCompressedClintW8SecondPmpLoadMmio
  ScalarAccessBoardExactPmaObservedCompressedClintW8SecondPmpStore
  ScalarAccessBoardExactPmaCompressedClintW8SecondPmpStoreMmio.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaObservedClintW8SecondPmpWindowStore
  ScalarAccessBoardExactPmaClintW8SecondPmpWindowMmio
  ScalarAccessBoardExactPmaObservedCompressedClintW8SecondPmpWindowStore
  ScalarAccessBoardExactPmaCompressedClintW8SecondPmpWindowStoreMmio.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedClintW8FirstPmp
  ScalarAccessBoardExactPmaClintW8FirstPmpMmio
  ScalarAccessBoardExactPmaObservedCompressedClintW8FirstPmp
  ScalarAccessBoardExactPmaCompressedClintW8FirstPmpMmio.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintW8WordSplitLoadClassifiedMmio
  ScalarAccessBoardExactPmaClintW8WordSplitStoreClassifiedMmio
  ScalarAccessBoardExactPmaCompressedClintW8WordSplitLoadClassifiedMmio
  ScalarAccessBoardExactPmaCompressedClintW8WordSplitStoreClassifiedMmio.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintNarrowSplitLoadClassifiedMmio
  ScalarAccessBoardExactPmaClintNarrowSplitStoreClassifiedMmio
  ScalarAccessBoardExactPmaCompressedClintNarrowSplitLoadClassifiedMmio
  ScalarAccessBoardExactPmaCompressedClintNarrowSplitStoreClassifiedMmio.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintAlignedLoadPmpMmio
  ScalarAccessBoardExactPmaObservedClintAlignedLoadPmp
  ScalarAccessBoardExactPmaObservedCompressedClintAlignedLoadPmp
  ScalarAccessBoardExactPmaObservedClintAlignedStorePmp
  ScalarAccessBoardExactPmaObservedCompressedClintAlignedStorePmp
  ScalarAccessBoardExactPmaClintAlignedStorePmpMmio
  ScalarAccessBoardExactPmaCompressedClintAlignedStorePmpMmio.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintWindowMisalignedLoadClassifiedMmio
  ScalarAccessBoardExactPmaClintWindowMisalignedStoreClassifiedMmio
  ScalarAccessBoardExactPmaCompressedClintWindowMisalignedLoadClassifiedMmio
  ScalarAccessBoardExactPmaCompressedClintWindowMisalignedStoreClassifiedMmio.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintAlignedLoadFaultCasesMmio
  ScalarAccessBoardExactPmaCompressedClintAlignedLoadFaultCasesMmio
  ScalarAccessBoardExactPmaClintAlignedStoreFaultCasesMmio
  ScalarAccessBoardExactPmaCompressedClintAlignedStoreFaultCasesMmio.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaObservedClintApertureLoadFault
  ScalarAccessBoardExactPmaClintApertureEdgeStoreRoutes.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintAlignedLoadSuccessMmio
  ScalarAccessBoardExactPmaCompressedClintAlignedLoadSuccessMmio
  ScalarAccessBoardExactPmaClintNativeStoreMmio
  ScalarAccessBoardExactPmaCompressedClintNativeStoreMmio.

Import ListNotations.
Open Scope Z_scope.

Section ExactDataOutcomes.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.



Definition scalar_exact_board_labelled_memory_csr_mmio_input i s mem : Prop :=
  scalar_exact_board_observed_clint_aligned_load_success_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_clint_aligned_load_success_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_native_store_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_clint_native_store_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_edge_bare_load_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_clint_edge_bare_load_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_edge_bare_store_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_clint_edge_bare_store_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_aligned_load_fault_cases_input initial_ram disk sectors i s mem \/
  (exists addr, scalar_exact_board_observed_compressed_clint_aligned_load_fault_cases_input
    initial_ram disk sectors addr i s mem) \/
  scalar_exact_board_observed_clint_aligned_store_fault_cases_input initial_ram disk sectors i s mem \/
  (exists addr, scalar_exact_board_observed_compressed_clint_aligned_store_fault_cases_input
    initial_ram disk sectors addr i s mem) \/
  scalar_exact_board_observed_clint_window_misaligned_load_fault_cases_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_window_misaligned_store_fault_cases_input initial_ram disk sectors i s mem \/
  (exists addr, scalar_exact_board_observed_compressed_clint_window_misaligned_load_fault_cases_input
    initial_ram disk sectors addr i s mem) \/
  (exists addr, scalar_exact_board_observed_compressed_clint_window_misaligned_store_fault_cases_input
    initial_ram disk sectors addr i s mem) \/
  scalar_exact_board_observed_clint_aligned_load_pmp_fault_input initial_ram disk sectors i s mem \/
  (exists addr, scalar_exact_board_observed_compressed_clint_aligned_load_pmp_fault_input
    initial_ram disk sectors addr i s mem) \/
  scalar_exact_board_observed_clint_aligned_store_pmp_fault_input initial_ram disk sectors i s mem \/
  (exists addr, scalar_exact_board_observed_compressed_clint_aligned_store_pmp_fault_input
    initial_ram disk sectors addr i s mem) \/
  scalar_exact_board_observed_clint_narrow_split_load_fault_cases_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_narrow_split_store_fault_cases_input initial_ram disk sectors i s mem \/
  (exists addr chunk, scalar_exact_board_observed_compressed_clint_narrow_split_load_fault_cases_input
    initial_ram disk sectors addr chunk i s mem) \/
  (exists addr chunk, scalar_exact_board_observed_compressed_clint_narrow_split_store_fault_cases_input
    initial_ram disk sectors addr chunk i s mem) \/
  scalar_exact_board_observed_clint_w8_word_split_load_cases_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_w8_word_split_store_fault_cases_input initial_ram disk sectors i s mem \/
  (exists addr, scalar_exact_board_observed_compressed_clint_w8_word_split_load_cases_input
    initial_ram disk sectors addr i s mem) \/
  (exists addr, scalar_exact_board_observed_compressed_clint_w8_word_split_store_fault_cases_input
    initial_ram disk sectors addr i s mem) \/
  scalar_exact_board_observed_clint_w8_load_first_pmp_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_w8_store_first_pmp_fault_input initial_ram disk sectors i s mem \/
  (exists addr, scalar_exact_board_observed_compressed_clint_w8_load_first_pmp_fault_input initial_ram disk sectors addr i s mem) \/
  (exists addr, scalar_exact_board_observed_compressed_clint_w8_store_first_pmp_fault_input initial_ram disk sectors addr i s mem) \/
  (exists addr, scalar_exact_board_observed_compressed_clint_w8_window_store_second_pmp_fault_input
    initial_ram disk sectors addr i s mem) \/
  scalar_exact_board_observed_clint_w8_window_store_second_pmp_fault_input initial_ram disk sectors i s mem \/
  (exists timer, scalar_exact_board_observed_compressed_clint_w8_load_second_pmp_fault_input
    initial_ram disk sectors timer i s mem) \/
  (exists timer, scalar_exact_board_observed_compressed_clint_w8_store_second_pmp_fault_input
    initial_ram disk sectors timer i s mem) \/
  scalar_exact_board_observed_clint_w8_load_second_pmp_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_w8_store_second_pmp_fault_input initial_ram disk sectors i s mem \/
  (exists addr, scalar_exact_board_observed_compressed_clint_w8_first_word_load_fault_input initial_ram disk sectors addr i s mem) \/
  (exists addr, scalar_exact_board_observed_compressed_clint_w8_first_word_store_fault_input initial_ram disk sectors addr i s mem) \/
  scalar_exact_board_observed_clint_w8_first_word_load_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_w8_first_word_store_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_labelled_memory_csr_input initial_ram disk sectors i s mem \/
  (exists target, scalar_exact_board_observed_clint_w8_plus_four_load_fault_input
    initial_ram disk sectors target i s mem \/
    scalar_exact_board_observed_compressed_clint_w8_plus_four_load_fault_input
      initial_ram disk sectors target i s mem) \/
  scalar_exact_board_observed_clint_w8_plus_four_store_fault_input initial_ram disk sectors i s mem \/
  (exists target, scalar_exact_board_observed_compressed_clint_w8_plus_four_store_fault_input
    initial_ram disk sectors target i s mem).

Theorem scalar_exact_board_labelled_memory_csr_mmio_matcher :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    scalar_exact_board_labelled_memory_csr_mmio_input.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary
    [Haligned_load_success | [Hcompressed_aligned_load_success | [Hnative_store_success |
     [Hcompressed_native_store_success | [Hedge_load | [Hcompressed_edge_load | [Hedge_store |
     [Hcompressed_edge_store | [Haligned_load_cases | [(addr & Hcompressed_aligned_load_cases) |
     [Haligned_store_cases | [(addr & Hcompressed_aligned_store_cases) | [Hmisaligned_load |
     [Hmisaligned_store | [(addr & Hcompressed_misaligned_load) |
     [(addr & Hcompressed_misaligned_store) | [Haligned_load | [(addr & Hcompressed_aligned_load) |
     [Haligned_store | [(addr & Hcompressed_aligned_store) | [Hnarrow_load | [Hnarrow_store |
     [(addr & chunk & Hcompressed_narrow_load) | [(addr & chunk & Hcompressed_narrow_store) |
     [Hword_split_load | [Hword_split_store | [(addr & Hcompressed_word_split_load) |
     [(addr & Hcompressed_word_split_store) | [Hfirst_pmp_load | [Hfirst_pmp_store |
     [(addr & Hcompressed_first_pmp_load) | [(addr & Hcompressed_first_pmp_store) |
     [(addr & Hcompressed_window_store) | [Hwindow_store |
     [(load_timer & Hcompressed_second_load) | [(store_timer & Hcompressed_second_store) |
     [Hsecond_load | [Hsecond_store | [(addr & Hcompressed_first_word_load) |
     [(addr & Hcompressed_first_word_store) | [Hfirst_word_load | [Hfirst_word_store | [Hlegacy |
     [(target & [Hadmit | HadmitC]) | [Hstore |
     (target & Hstore)]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]] Hrun.
  - exact (scalar_exact_board_observed_clint_aligned_load_success_mmio_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Haligned_load_success Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_aligned_load_success_mmio_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Hcompressed_aligned_load_success Hrun).
  - exact (scalar_exact_board_observed_clint_native_store_mmio_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Hnative_store_success Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_native_store_mmio_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Hcompressed_native_store_success Hrun).
  - exact (scalar_exact_board_observed_clint_edge_bare_load_fault_mmio_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Hedge_load Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_edge_bare_load_fault_mmio_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Hcompressed_edge_load Hrun).
  - exact (scalar_exact_board_observed_clint_edge_bare_store_fault_mmio_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Hedge_store Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_edge_bare_store_fault_mmio_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Hcompressed_edge_store Hrun).
  - exact (scalar_exact_board_observed_clint_aligned_load_fault_cases_mmio_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Haligned_load_cases Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_aligned_load_fault_cases_mmio_matcher
      initial_ram disk sectors addr i sys h s waiting final final_mem trace Hboundary Hcompressed_aligned_load_cases Hrun).
  - exact (scalar_exact_board_observed_clint_aligned_store_fault_cases_mmio_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Haligned_store_cases Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_aligned_store_fault_cases_mmio_matcher
      initial_ram disk sectors addr i sys h s waiting final final_mem trace Hboundary Hcompressed_aligned_store_cases Hrun).
  - exact (scalar_exact_board_observed_clint_window_misaligned_load_fault_cases_mmio_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Hmisaligned_load Hrun).
  - exact (scalar_exact_board_observed_clint_window_misaligned_store_fault_cases_mmio_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Hmisaligned_store Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_window_misaligned_load_fault_cases_mmio_matcher
      initial_ram disk sectors addr i sys h s waiting final final_mem trace Hboundary Hcompressed_misaligned_load Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_window_misaligned_store_fault_cases_mmio_matcher
      initial_ram disk sectors addr i sys h s waiting final final_mem trace Hboundary Hcompressed_misaligned_store Hrun).
  - exact (scalar_exact_board_observed_clint_aligned_load_pmp_fault_mmio_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Haligned_load Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_aligned_load_pmp_fault_mmio_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary
      (ex_intro _ addr Hcompressed_aligned_load) Hrun).
  - exact (scalar_exact_board_observed_clint_aligned_store_pmp_fault_mmio_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Haligned_store Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_aligned_store_pmp_fault_mmio_matcher
      initial_ram disk sectors addr i sys h s waiting final final_mem trace Hboundary Hcompressed_aligned_store Hrun).
  - exact (scalar_exact_board_observed_clint_narrow_split_load_fault_cases_mmio_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Hnarrow_load Hrun).
  - exact (scalar_exact_board_observed_clint_narrow_split_store_fault_cases_mmio_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Hnarrow_store Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_narrow_split_load_fault_cases_mmio_matcher
      initial_ram disk sectors addr chunk i sys h s waiting final final_mem trace Hboundary Hcompressed_narrow_load Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_narrow_split_store_fault_cases_mmio_matcher
      initial_ram disk sectors addr chunk i sys h s waiting final final_mem trace Hboundary Hcompressed_narrow_store Hrun).
  - exact (scalar_exact_board_observed_clint_w8_word_split_load_cases_mmio_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Hword_split_load Hrun).
  - exact (scalar_exact_board_observed_clint_w8_word_split_store_fault_cases_mmio_matcher
      initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Hword_split_store Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_w8_word_split_load_cases_mmio_matcher
      initial_ram disk sectors addr i sys h s waiting final final_mem trace Hboundary Hcompressed_word_split_load Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_w8_word_split_store_fault_cases_mmio_matcher
      initial_ram disk sectors addr i sys h s waiting final final_mem trace Hboundary Hcompressed_word_split_store Hrun).
  - exact (scalar_exact_board_observed_clint_w8_load_first_pmp_fault_mmio_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hboundary Hfirst_pmp_load Hrun).
  - exact (scalar_exact_board_observed_clint_w8_store_first_pmp_fault_mmio_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hboundary Hfirst_pmp_store Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_w8_load_first_pmp_fault_mmio_matcher initial_ram disk sectors
      addr i sys h s waiting final final_mem trace Hboundary Hcompressed_first_pmp_load Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_w8_store_first_pmp_fault_mmio_matcher initial_ram disk sectors
      addr i sys h s waiting final final_mem trace Hboundary Hcompressed_first_pmp_store Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_w8_window_store_second_pmp_fault_mmio_matcher
      initial_ram disk sectors addr i sys h s waiting final final_mem trace Hboundary Hcompressed_window_store Hrun).
  - exact (scalar_exact_board_observed_clint_w8_window_store_second_pmp_fault_mmio_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hboundary Hwindow_store Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_w8_load_second_pmp_fault_mmio_matcher
      initial_ram disk sectors load_timer i sys h s waiting final final_mem trace Hboundary Hcompressed_second_load Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_w8_store_second_pmp_fault_mmio_matcher
      initial_ram disk sectors store_timer i sys h s waiting final final_mem trace Hboundary Hcompressed_second_store Hrun).
  - exact (scalar_exact_board_observed_clint_w8_load_second_pmp_fault_mmio_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hboundary Hsecond_load Hrun).
  - exact (scalar_exact_board_observed_clint_w8_store_second_pmp_fault_mmio_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hboundary Hsecond_store Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_w8_first_word_load_fault_mmio_matcher initial_ram disk sectors
      addr i sys h s waiting final final_mem trace Hboundary Hcompressed_first_word_load Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_w8_first_word_store_fault_mmio_matcher initial_ram disk sectors
      addr i sys h s waiting final final_mem trace Hboundary Hcompressed_first_word_store Hrun).
  - exact (scalar_exact_board_observed_clint_w8_first_word_load_fault_mmio_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hboundary Hfirst_word_load Hrun).
  - exact (scalar_exact_board_observed_clint_w8_first_word_store_fault_mmio_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hboundary Hfirst_word_store Hrun).
  - exact (scalar_exact_board_mmio_trace_matcher_from_data initial_ram disk sectors _
      (scalar_exact_board_labelled_memory_csr_matcher initial_ram disk sectors)
      i sys h s waiting final final_mem trace Hboundary Hlegacy Hrun).
  - destruct (scalar_exact_board_observed_clint_w8_plus_four_load_fault_round
      initial_ram disk sectors target i sys h s waiting final final_mem trace Hboundary Hadmit Hrun)
      as (fetch_txns & sys1 & h1 & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
    set (fault := scalar_clint_w8_plus_four_fault_addr target).
    set (txns := scalar_clint_w8_plus_four_load_txns target (sys_clint sys)).
    set (prefix := match target with
      | Some timer => [scalar_clint_word_load_txn (scalar_clint_w8_timer_high_word timer)
          (sys_clint sys)]
      | None => []
      end).
    set (observation := mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) fault)
      (fetch_txns ++ txns)).
    exists sys1, h1, observation. split; [exact Hmemory|]. split; [exact Hnext|].
    eapply ScalarMmioTraceLoadFault with (prefix := prefix) (fault := fault) (width := W4).
    + exact Hsource.
    + unfold prefix. destruct target; [constructor; constructor | constructor].
    + change (board_mmio_trace board (macro_bus_trace observation) =
        prefix ++ [scalar_clint_w8_plus_four_fault_txn target]).
      change (board_mmio_trace board (macro_bus_trace observation) = txns) in Hmmio.
      rewrite Hmmio. destruct target; reflexivity.
    + reflexivity.
    + exact Hobserved.
    + exact Hclock.
  - destruct (scalar_exact_board_observed_compressed_clint_w8_plus_four_load_fault_round
      initial_ram disk sectors target i sys h s waiting final final_mem trace Hboundary HadmitC Hrun)
      as (fetch_txns & sys1 & h1 & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
    set (fault := scalar_clint_w8_plus_four_fault_addr target).
    set (txns := scalar_clint_w8_plus_four_load_txns target (sys_clint sys)).
    set (prefix := match target with
      | Some timer => [scalar_clint_word_load_txn (scalar_clint_w8_timer_high_word timer)
          (sys_clint sys)]
      | None => []
      end).
    set (observation := mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) fault)
      (fetch_txns ++ txns)).
    exists sys1, h1, observation. split; [exact Hmemory|]. split; [exact Hnext|].
    eapply ScalarMmioTraceLoadFault with (prefix := prefix) (fault := fault) (width := W4).
    + exact Hsource.
    + unfold prefix. destruct target; [constructor; constructor | constructor].
    + change (board_mmio_trace board (macro_bus_trace observation) =
        prefix ++ [scalar_clint_w8_plus_four_fault_txn target]).
      change (board_mmio_trace board (macro_bus_trace observation) = txns) in Hmmio.
      rewrite Hmmio. destruct target; reflexivity.
    + reflexivity.
    + exact Hobserved.
    + exact Hclock.
  - destruct (scalar_exact_board_observed_clint_w8_plus_four_store_fault_round
      initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Hstore Hrun)
      as (target & rs2 & fetch_txns & sys1 & h1 & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
    set (source := read_xreg h rs2).
    set (fault := scalar_clint_w8_plus_four_fault_addr target).
    set (txns := scalar_clint_w8_plus_four_store_txns target source).
    set (written := scalar_clint_w8_plus_four_store_sys target sys source).
    set (prefix := scalar_clint_w8_plus_four_store_prefix target source).
    set (payload := scalar_clint_w8_plus_four_store_fault_payload target source).
    set (observation := mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) fault)
      (fetch_txns ++ txns)).
    exists sys1, h1, observation. split; [exact Hmemory|]. split; [exact Hnext|].
    eapply ScalarMmioTraceStoreFault with (prefix := prefix) (fault := fault) (width := W4)
      (value := payload) (tval := fault) (after_store := written).
    + exact Hsource.
    + unfold prefix, scalar_clint_w8_plus_four_store_prefix.
      destruct target; [constructor; [exact I|constructor]|constructor].
    + change (board_mmio_trace board (macro_bus_trace observation) =
        prefix ++ [(BusStore fault W4 payload, BusFault)]).
      change (board_mmio_trace board (macro_bus_trace observation) = board_mmio_trace board txns) in Hmmio.
      rewrite Hmmio. exact (scalar_clint_w8_plus_four_store_mmio_projection target source).
    + reflexivity.
    + exact Hobserved.
    + exact Hclock.
  - destruct (scalar_exact_board_observed_compressed_clint_w8_plus_four_store_fault_round
      initial_ram disk sectors target i sys h s waiting final final_mem trace Hboundary Hstore Hrun)
      as (rs2 & fetch_txns & sys1 & h1 & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
    set (source := read_xreg h rs2).
    set (fault := scalar_clint_w8_plus_four_fault_addr target).
    set (txns := scalar_clint_w8_plus_four_store_txns target source).
    set (written := scalar_clint_w8_plus_four_store_sys target sys source).
    set (prefix := scalar_clint_w8_plus_four_store_prefix target source).
    set (payload := scalar_clint_w8_plus_four_store_fault_payload target source).
    set (observation := mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) fault)
      (fetch_txns ++ txns)).
    exists sys1, h1, observation. split; [exact Hmemory|]. split; [exact Hnext|].
    eapply ScalarMmioTraceStoreFault with (prefix := prefix) (fault := fault) (width := W4)
      (value := payload) (tval := fault) (after_store := written).
    + exact Hsource.
    + unfold prefix, scalar_clint_w8_plus_four_store_prefix.
      destruct target; [constructor; [exact I|constructor]|constructor].
    + change (board_mmio_trace board (macro_bus_trace observation) =
        prefix ++ [(BusStore fault W4 payload, BusFault)]).
      change (board_mmio_trace board (macro_bus_trace observation) = board_mmio_trace board txns) in Hmmio.
      rewrite Hmmio. exact (scalar_clint_w8_plus_four_store_mmio_projection target source).
    + reflexivity.
    + exact Hobserved.
    + exact Hclock.
Qed.

Theorem scalar_exact_board_replay_labelled_memory_csr_mmio_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_labelled_memory_csr_mmio_input
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_mmio_trace_schedule initial_ram disk sectors sys0 h0 s0
      inputs boundaries observations sysf hf /\
    sail_schedule_outcomes handle s0 (board_memory sys0) inputs boundaries
      (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  destruct (scalar_exact_board_replay_mmio_trace_schedule_from_reset_with_matcher
    initial_ram disk sectors scalar_exact_board_labelled_memory_csr_mmio_input
    inputs boundaries sf memf scalar_exact_board_labelled_memory_csr_mmio_matcher Hschedule)
    as (sysf & hf & observations & Hsteps & Hrelaxed & Hboundary & Hmemory).
  exists sysf, hf, observations. split; [exact Hsteps|].
  split; [|exact (conj Hrelaxed (conj Hboundary Hmemory))].
  exact (scalar_exact_board_mmio_trace_schedule_projects_outcomes initial_ram disk sectors
    sys0 h0 s0 inputs boundaries observations sysf hf Hsteps).
Qed.

Theorem scalar_exact_board_replay_labelled_memory_csr_mmio_from_reset_with_pmp_slot16_trace
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle
    (fun i s mem => scalar_pmp_slot16_not_tor_locked s ->
      scalar_exact_board_labelled_memory_csr_mmio_input i s mem)
    s0 (board_memory sys0) inputs boundaries sf memf ->
  Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) boundaries ->
  exists sysf hf observations,
    scalar_exact_board_mmio_trace_schedule initial_ram disk sectors sys0 h0 s0
      inputs boundaries observations sysf hf /\
    sail_schedule_outcomes handle s0 (board_memory sys0) inputs boundaries
      (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule Hsafe.
  apply scalar_exact_board_replay_labelled_memory_csr_mmio_from_reset.
  eapply scalar_exact_board_schedule_discharge_pmp_slot16; [exact Hschedule|exact Hsafe|].
  apply scalar_pmp_slot16_not_tor_locked_exact_board_reset.
Qed.

End ExactDataOutcomes.
