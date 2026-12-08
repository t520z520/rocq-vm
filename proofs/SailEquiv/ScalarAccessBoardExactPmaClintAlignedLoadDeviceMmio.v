(** * Ordered MMIO evidence for rejected aligned CLINT loads *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome BoardMmioTrace
  ScalarAccessBoardExactPmaMmioTraceReplay ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaObservedClintAlignedLoadDevice
  ScalarAccessBoardExactPmaObservedCompressedClintAlignedLoadDevice.

Import ListNotations.
Open Scope Z_scope.

Section ExactClintAlignedLoadDeviceMmio.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Theorem scalar_exact_board_observed_clint_aligned_load_device_fault_mmio_matcher :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (scalar_exact_board_observed_clint_aligned_load_device_fault_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hadmit Hrun.
  destruct (scalar_exact_board_observed_clint_aligned_load_device_fault_round
    initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Hadmit Hrun)
    as (addr & w & fetch_txns & sys1 & h1 & _ & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (txn := scalar_clint_window_load_fault_txn addr w).
  set (observation := mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) addr)
    (fetch_txns ++ [txn])).
  exists sys1, h1, observation. split; [exact Hmemory|]. split; [exact Hnext|].
  eapply ScalarMmioTraceLoadFault with (prefix := []) (fault := addr) (width := w).
  - exact Hsource.
  - constructor.
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
Qed.

Theorem scalar_exact_board_observed_compressed_clint_aligned_load_device_fault_mmio_matcher :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (fun i s mem => exists addr,
      scalar_exact_board_observed_compressed_clint_aligned_load_device_fault_input
        initial_ram disk sectors addr i s mem).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (addr & Hadmit) Hrun.
  destruct (scalar_exact_board_observed_compressed_clint_aligned_load_device_fault_round
    initial_ram disk sectors addr i sys h s waiting final final_mem trace Hboundary Hadmit Hrun)
    as (w & fetch_txns & sys1 & h1 & _ & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (txn := scalar_clint_window_load_fault_txn addr w).
  set (observation := mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) addr)
    (fetch_txns ++ [txn])).
  exists sys1, h1, observation. split; [exact Hmemory|]. split; [exact Hnext|].
  eapply ScalarMmioTraceLoadFault with (prefix := []) (fault := addr) (width := w).
  - exact Hsource.
  - constructor.
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
Qed.

End ExactClintAlignedLoadDeviceMmio.
