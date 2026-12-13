(** * Ordered empty-MMIO evidence for first-fragment CLINT PMP denial *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome BoardMmioTrace
  ScalarAccessBoardExactPmaMmioTraceReplay ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaObservedClintNarrowSplitFirstPmpLoad
  ScalarAccessBoardExactPmaObservedCompressedClintNarrowSplitFirstPmpLoad.

Import ListNotations.
Open Scope Z_scope.

Section ExactClintNarrowSplitFirstPmpLoadMmio.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Theorem scalar_exact_board_observed_clint_narrow_split_load_first_pmp_fault_mmio_matcher :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (scalar_exact_board_observed_clint_narrow_split_load_first_pmp_fault_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hadmit Hrun.
  destruct (scalar_exact_board_observed_clint_narrow_split_load_first_pmp_fault_round
    initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Hadmit Hrun)
    as (addr & w & chunk & fetch_txns & sys1 & h1 & Hscope & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (observation := mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) addr)
    (fetch_txns ++ [])).
  exists sys1, h1, observation. split; [exact Hmemory|]. split; [exact Hnext|].
  eapply ScalarMmioTraceReadPrefixFault with (prefix := []) (fault := addr).
  - exact Hsource.
  - constructor.
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
Qed.

Theorem scalar_exact_board_observed_compressed_clint_narrow_split_load_first_pmp_fault_mmio_matcher :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (fun i s mem => exists addr chunk,
      scalar_exact_board_observed_compressed_clint_narrow_split_load_first_pmp_fault_input
        initial_ram disk sectors addr chunk i s mem).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (addr & chunk & Hadmit) Hrun.
  destruct (scalar_exact_board_observed_compressed_clint_narrow_split_load_first_pmp_fault_round
    initial_ram disk sectors addr chunk i sys h s waiting final final_mem trace Hboundary Hadmit Hrun)
    as (w & fetch_txns & sys1 & h1 & Hscope & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (observation := mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) addr)
    (fetch_txns ++ [])).
  exists sys1, h1, observation. split; [exact Hmemory|]. split; [exact Hnext|].
  eapply ScalarMmioTraceReadPrefixFault with (prefix := []) (fault := addr).
  - exact Hsource.
  - constructor.
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
Qed.

End ExactClintNarrowSplitFirstPmpLoadMmio.
