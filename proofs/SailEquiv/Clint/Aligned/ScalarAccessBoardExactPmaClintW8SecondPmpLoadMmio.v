(** * Ordered MMIO evidence for a CLINT read followed by a second-fragment PMP denial *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome BoardMmioTrace
  ScalarAccessBoardExactPmaMmioTraceReplay ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaClintW8PlusFourLoadSource
  ScalarAccessBoardExactPmaObservedClintW8SecondPmpLoad.

Import ListNotations.
Open Scope Z_scope.

Section ExactClintW8SecondPmpLoadMmio.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Theorem scalar_exact_board_observed_clint_w8_load_second_pmp_fault_mmio_matcher :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (scalar_exact_board_observed_clint_w8_load_second_pmp_fault_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hadmit Hrun.
  destruct (scalar_exact_board_observed_clint_w8_load_second_pmp_fault_round
    initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Hadmit Hrun)
    as (timer & fetch_txns & sys1 & h1 & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (addr := scalar_clint_w8_plus_four_load_addr (Some timer)).
  set (txn := scalar_clint_word_load_txn (scalar_clint_w8_timer_high_word timer) (sys_clint sys)).
  set (observation := mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) (bv_add_Z addr 4))
    (fetch_txns ++ [txn])).
  exists sys1, h1, observation. split; [exact Hmemory|]. split; [exact Hnext|].
  eapply ScalarMmioTraceReadPrefixFault with (prefix := [txn]) (fault := bv_add_Z addr 4).
  - exact Hsource.
  - constructor; [exact I|constructor].
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
Qed.

End ExactClintW8SecondPmpLoadMmio.
