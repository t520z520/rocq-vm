(** * Add compressed W4 MSIP writes to the exact device outcome relation *)
From Stdlib Require Import List.
From RocqVM.Base Require Import BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome
  ScalarAccessBoardExactPmaTimerLoad ScalarAccessBoardExactPmaTimerOutcome
  ScalarAccessBoardExactPmaMsipStore ScalarAccessBoardExactPmaMsipWordStoreRound
  ScalarAccessBoardExactPmaObservedCompressedMsipWordStore.

Import ListNotations.

Theorem scalar_exact_board_observed_compressed_msip0_word_store_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_timer_outcome_matcher initial_ram disk sectors
    (scalar_exact_board_observed_compressed_msip0_word_store_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hinput Hrun.
  destruct (scalar_exact_board_observed_compressed_msip0_word_store_round
    initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Hinput Hrun)
    as (fetch_txns & data & sys_final & retired & Hmemory & Hsource &
      Hprojection & Hobserve & Hclock & Hnext).
  set (sys_written := scalar_source_write_msip0 sys (zext64 data)).
  set (txn := scalar_source_msip0_word_store_txn data).
  exists sys_written, sys_final, retired, (mkHartMacroObservation HRetired (fetch_txns ++ [txn])), txn.
  split; [exact Hmemory|].
  constructor.
  - exact Hsource.
  - apply ScalarExactBoardClintSoftwareWordWrite.
  - exact Hprojection.
  - reflexivity.
  - exact Hobserve.
  - exact Hclock.
  - exact Hnext.
Qed.
