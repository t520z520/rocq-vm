(** * Label observed CLINT split faults with the first routed fragment *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome BoundaryOutcomeAgreement
  ScalarAccessBoardExactPmaTimerOutcome ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintNarrowWindowVirtual ScalarAccessBoardExactPmaClintNarrowWindowRound
  ScalarAccessBoardExactPmaClintSplitWindowSource ScalarAccessBoardExactPmaObservedClintSplitWindow.

Import ListNotations.
Open Scope Z_scope.

Section ExactClintSplitOutcomes.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Lemma scalar_clint_split_window_narrow_access addr w chunk :
  scalar_clint_window_narrow_split addr w chunk ->
  scalar_clint_narrow_window_access addr chunk.
Proof.
  intro Hscope.
  pose proof Hscope as (_ & Hchunk & _ & _ & Hnative).
  split; [exact Hchunk|]. split; [now apply (scalar_clint_window_split_first_range addr w)|].
  destruct Hchunk as [-> | ->]; [apply Z.rem_1_r|].
  change (Z.rem (bv_unsigned addr) 2 = 0).
  rewrite Z.rem_mod_nonneg by (pose proof (bv_unsigned_in_range 64 addr); lia).
  unfold scalar_uniform_width in Hnative.
  cbn beta zeta in Hnative.
  destruct (bv_unsigned addr mod 2 =? 0) eqn:Hmod; [now apply Z.eqb_eq|].
  rewrite ?Hmod in Hnative. cbn [andb] in Hnative.
  destruct ((bv_unsigned addr mod 8 =? 0) &&
    (Z.of_nat (width_bytes w) mod 8 =? 0))%bool; [discriminate Hnative|].
  destruct ((bv_unsigned addr mod 4 =? 0) &&
    (Z.of_nat (width_bytes w) mod 4 =? 0))%bool; discriminate Hnative.
Qed.

Theorem scalar_exact_board_observed_clint_split_window_load_fault_outcome_matcher :
  scalar_exact_board_timer_outcome_matcher initial_ram disk sectors
    (scalar_exact_board_observed_clint_split_window_load_fault_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hinput Hrun.
  destruct (scalar_exact_board_observed_clint_split_window_load_fault_round initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hinput Hrun)
    as (addr & w & chunk & fetch_txns & sys' & h' & Hscope & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (txn := scalar_clint_window_load_fault_txn addr chunk).
  exists sys, sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) addr)
    (fetch_txns ++ [txn])), txn.
  split; [exact Hmemory|]. constructor.
  - exact Hsource.
  - apply ScalarExactBoardClintWindowLoadFault.
    now apply scalar_clint_split_window_narrow_access with (w := w).
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
Qed.

Theorem scalar_exact_board_observed_clint_split_window_store_fault_outcome_matcher :
  scalar_exact_board_timer_outcome_matcher initial_ram disk sectors
    (scalar_exact_board_observed_clint_split_window_store_fault_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hinput Hrun.
  destruct (scalar_exact_board_observed_clint_split_window_store_fault_round initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hinput Hrun)
    as (addr & w & chunk & rs2 & fetch_txns & sys' & h' & Hscope & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (txn := scalar_clint_window_store_fault_txn addr chunk (read_xreg h rs2)).
  set (device_txn := scalar_clint_window_store_mmio_fault_txn addr chunk (read_xreg h rs2)).
  exists sys, sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) addr)
    (fetch_txns ++ [txn])), device_txn.
  split; [exact Hmemory|]. constructor.
  - exact Hsource.
  - apply ScalarExactBoardClintWindowStoreFault.
    now apply scalar_clint_split_window_narrow_access with (w := w).
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
Qed.

End ExactClintSplitOutcomes.
