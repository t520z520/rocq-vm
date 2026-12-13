(** * Add compressed timer writes to the exact device outcome relation *)
From Stdlib Require Import List.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome
  ScalarAccessBoardExactPmaTimerLoad ScalarAccessBoardExactPmaTimerOutcome
  ScalarAccessBoardExactPmaCompressedTimerStoreRound
  ScalarAccessBoardExactPmaObservedCompressedTimerStore.

Import ListNotations.

Theorem scalar_exact_board_observed_compressed_w8_timer_store_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_timer_outcome_matcher initial_ram disk sectors
    (scalar_exact_board_observed_compressed_w8_timer_store_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hinput Hrun.
  destruct (scalar_exact_board_observed_compressed_w8_timer_store_round
    initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Hinput Hrun)
    as (timer & fetch_txns & value & sys_final & retired & Hmemory & Hsource &
      Hprojection & Hobserve & Hclock & Hnext).
  set (sys_written := scalar_source_write_clint_timer timer sys value).
  set (txn := scalar_source_clint_timer_store_txn timer value).
  exists sys_written, sys_final, retired, (mkHartMacroObservation HRetired (fetch_txns ++ [txn])), txn.
  split; [exact Hmemory|].
  constructor.
  - exact Hsource.
  - destruct timer; [apply ScalarExactBoardTimerTimeWrite | apply ScalarExactBoardTimerCompareWrite].
  - exact Hprojection.
  - destruct timer; reflexivity.
  - exact Hobserve.
  - exact Hclock.
  - exact Hnext.
Qed.
