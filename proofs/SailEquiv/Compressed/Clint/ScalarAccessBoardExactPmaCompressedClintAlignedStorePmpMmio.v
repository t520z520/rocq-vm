(** * MMIO-trace replay for a compressed CLINT store denied before its first write *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome BoundaryOutcomeAgreement
  ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaObservedCompressedClintAlignedStorePmp.

Open Scope Z_scope.

Theorem scalar_exact_board_observed_compressed_clint_aligned_store_pmp_fault_mmio_matcher
    `{FloatOps} initial_ram disk sectors (addr : paddr) :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (scalar_exact_board_observed_compressed_clint_aligned_store_pmp_fault_input initial_ram disk sectors addr).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hinput Hrun.
  destruct (scalar_exact_board_observed_compressed_clint_aligned_store_pmp_fault_round initial_ram disk sectors
    addr i sys h s waiting final final_mem trace Hboundary Hinput Hrun)
    as (fetch_txns & sys' & h' & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  exists sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) addr)
    fetch_txns).
  split; [exact Hmemory|]. split; [exact Hnext|].
  eapply ScalarMmioTraceNoDeviceStoreFault with (fault := addr).
  - exact Hsource.
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
Qed.
