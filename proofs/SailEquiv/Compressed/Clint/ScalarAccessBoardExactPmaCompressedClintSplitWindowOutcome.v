(** * Label observed compressed CLINT split faults *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome BoundaryOutcomeAgreement
  ScalarAccessBoardExactPmaTimerOutcome ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintNarrowWindowVirtual ScalarAccessBoardExactPmaClintNarrowWindowRound
  ScalarAccessBoardExactPmaClintSplitWindowOutcome ScalarAccessBoardExactPmaObservedCompressedClintSplitWindow.

Import ListNotations.
Open Scope Z_scope.

Section ExactClintSplitOutcomes.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Theorem scalar_exact_board_observed_compressed_clint_split_window_load_fault_outcome_matcher addr chunk :
  scalar_exact_board_timer_outcome_matcher initial_ram disk sectors
    (scalar_exact_board_observed_compressed_clint_split_window_load_fault_input initial_ram disk sectors addr chunk).
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hinput Hrun.
  destruct (scalar_exact_board_observed_compressed_clint_split_window_load_fault_round initial_ram disk sectors addr chunk
    i sys h s waiting final final_mem trace Hinvariant Hinput Hrun)
    as (w & fetch_txns & sys' & h' & Hscope & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (txn := scalar_clint_window_load_fault_txn addr chunk).
  exists sys, sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) addr)
    (fetch_txns ++ [txn])), txn.
  split; [exact Hmemory|]. constructor.
  - exact Hsource.
  - apply ScalarExactBoardClintWindowLoadFault.
    now apply ScalarAccessBoardExactPmaClintSplitWindowOutcome.scalar_clint_split_window_narrow_access with (w := w).
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
Qed.

Theorem scalar_exact_board_observed_compressed_clint_split_window_store_fault_outcome_matcher addr chunk :
  scalar_exact_board_timer_outcome_matcher initial_ram disk sectors
    (scalar_exact_board_observed_compressed_clint_split_window_store_fault_input initial_ram disk sectors addr chunk).
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hinput Hrun.
  destruct (scalar_exact_board_observed_compressed_clint_split_window_store_fault_round initial_ram disk sectors addr chunk
    i sys h s waiting final final_mem trace Hinvariant Hinput Hrun)
    as (w & rs2 & fetch_txns & sys' & h' & Hscope & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (txn := scalar_clint_window_store_fault_txn addr chunk (read_xreg h rs2)).
  set (device_txn := scalar_clint_window_store_mmio_fault_txn addr chunk (read_xreg h rs2)).
  exists sys, sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) addr)
    (fetch_txns ++ [txn])), device_txn.
  split; [exact Hmemory|]. constructor.
  - exact Hsource.
  - apply ScalarExactBoardClintWindowStoreFault.
    now apply ScalarAccessBoardExactPmaClintSplitWindowOutcome.scalar_clint_split_window_narrow_access with (w := w).
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
Qed.

End ExactClintSplitOutcomes.
