(** * Add actual compressed W4 CLINT loads to the exact device outcome relation *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro
  SailPhysicalBus ScalarAccessSourceBoardMacro MacroSchedule SeqMacroOutcome
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaTimerOutcome ScalarAccessBoardExactPmaObservedCompressedClintWordLoad
  ScalarAccessBoardClintWordLoadRoute.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_observed_compressed_w4_clint_load_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_timer_outcome_matcher initial_ram disk sectors
    (scalar_exact_board_observed_compressed_w4_clint_load_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hinvariant Hrun)
    as (target & Hobserve & Hroute).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) waiting final final_mem trace
    Hexit Htick Hrun) as Hfixed.
  pose proof Hobserve as Hobserve_fixed.
  rewrite Hexit in Hobserve_fixed, Hroute.
  destruct (scalar_exact_board_reachable_observed_compressed_w4_clint_load
    target initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    Hinvariant Hfixed Hobserve_fixed Hroute) as
    (info & half & fetch_txns & tlb & ic & retired & _ & _ & _ & _ & Hprojection & Hsource &
      _ & _ & _ & _ & Hmemory & Hclock & Hnext & _).
  set (txn := scalar_clint_word_load_txn target (sys_clint sys)).
  exists sys, (scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys))), retired,
    (mkHartMacroObservation HRetired (fetch_txns ++ [txn])), txn.
  split; [exact Hmemory|].
  constructor.
  - exact Hsource.
  - apply ScalarExactBoardClintWordRead.
  - exact Hprojection.
  - reflexivity.
  - exact Hobserve.
  - exact Hclock.
  - exact Hnext.
Qed.
