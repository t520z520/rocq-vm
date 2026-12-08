(** * MMIO-trace replay for a compressed CLINT store denied before its first write *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome BoundaryOutcomeAgreement
  ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaObservedCompressedClintNarrowSplitPmpStore.

Open Scope Z_scope.

Theorem scalar_exact_board_observed_compressed_clint_narrow_split_store_pmp_fault_mmio_matcher
    `{FloatOps} initial_ram disk sectors (addr : paddr) (chunk : AccessWidth) (denied : nat) :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (scalar_exact_board_observed_compressed_clint_narrow_split_store_pmp_fault_input initial_ram disk sectors addr chunk denied).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hinput Hrun.
  destruct (scalar_exact_board_observed_compressed_clint_narrow_split_store_pmp_fault_round initial_ram disk sectors
    addr chunk denied i sys h s waiting final final_mem trace Hboundary Hinput Hrun)
    as (fetch_txns & sys' & h' & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (fault := bv_add_Z addr (Z.of_nat denied * width_bytes_Z chunk)).
  exists sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) fault)
    fetch_txns).
  split; [exact Hmemory|]. split; [exact Hnext|].
  eapply ScalarMmioTraceNoDeviceStoreFault with (fault := fault).
  - exact Hsource.
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
Qed.
