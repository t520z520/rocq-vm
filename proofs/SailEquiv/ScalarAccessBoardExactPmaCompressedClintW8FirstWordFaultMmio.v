(** * Ordered MMIO evidence for compressed CLINT doubleword faults at the first W4 fragment *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome BoardMmioTrace
  ScalarAccessBoardExactPmaMmioTraceReplay ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaObservedCompressedClintW8FirstWordFault.

Import ListNotations.
Open Scope Z_scope.

Section ExactClintW8FirstWordFaultMmio.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Theorem scalar_exact_board_observed_compressed_clint_w8_first_word_load_fault_mmio_matcher addr :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (scalar_exact_board_observed_compressed_clint_w8_first_word_load_fault_input initial_ram disk sectors addr).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hadmit Hrun.
  destruct (scalar_exact_board_observed_compressed_clint_w8_first_word_load_fault_round
    initial_ram disk sectors addr i sys h s waiting final final_mem trace Hboundary Hadmit Hrun)
    as (fetch_txns & sys1 & h1 & _ & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (txn := scalar_clint_window_load_fault_txn addr W4).
  set (observation := mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) addr)
    (fetch_txns ++ [txn])).
  exists sys1, h1, observation. split; [exact Hmemory|]. split; [exact Hnext|].
  eapply ScalarMmioTraceLoadFault with (prefix := []) (fault := addr) (width := W4).
  - exact Hsource.
  - constructor.
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
Qed.

Theorem scalar_exact_board_observed_compressed_clint_w8_first_word_store_fault_mmio_matcher addr :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (scalar_exact_board_observed_compressed_clint_w8_first_word_store_fault_input initial_ram disk sectors addr).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hadmit Hrun.
  destruct (scalar_exact_board_observed_compressed_clint_w8_first_word_store_fault_round
    initial_ram disk sectors addr i sys h s waiting final final_mem trace Hboundary Hadmit Hrun)
    as (rs2 & fetch_txns & sys1 & h1 & _ & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (source := read_xreg h rs2).
  set (txn := scalar_clint_window_store_fault_txn addr W4 source).
  set (payload := mmio_store_word W4 (le_bytes_to_word64 (word_to_le_bytes W4 source))).
  set (observation := mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) addr)
    (fetch_txns ++ [txn])).
  exists sys1, h1, observation. split; [exact Hmemory|]. split; [exact Hnext|].
  eapply ScalarMmioTraceStoreFault with (prefix := []) (fault := addr) (width := W4)
    (value := payload) (tval := addr) (after_store := sys).
  - exact Hsource.
  - constructor.
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
Qed.

End ExactClintW8FirstWordFaultMmio.
