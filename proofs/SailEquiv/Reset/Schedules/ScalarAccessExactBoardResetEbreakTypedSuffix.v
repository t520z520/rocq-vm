(** * Append one generated EBREAK trap at a ready bare exact-board endpoint *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM Interface.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaReachableDataProfile.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardMixedIntegerRamSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetEbreakMatchedFetchProvider.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardEbreakTypedRound.
Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reset_ebreak_typed_suffix `{FloatOps}
    (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z)
    (sys : SysState) (h : HartState) (s : ST.regstate) (step_no : Z) :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  mixed_integer_source_ready h ->
  scalar_exact_board_reset_ebreak_fetch_head (sys_ram sys) (csr_pmp (hart_csr h)) (hart_pc h) ->
  exists sys' h' final trace txns tlb ic,
    h' = apply_trap (set_icache (set_tlb h tlb) ic) false 3 (hart_pc h) /\
    scalar_exact_board_ram_outcome_schedule initial_ram disk sectors sys h s
      [ScalarAccessExactBoardEbreakTypedRound.ebreak_input sys step_no]
      [(false, final, mkSailPhysicalMemory (sys_rom sys') (sys_ram sys'), trace)]
      [mkHartMacroObservation (HTrap false 3 (hart_pc h)) txns] sys' h'.
Proof.
  intros Hinv Hready Hhead.
  destruct (scalar_exact_board_reset_ebreak_matched_fetch_provider
    initial_ram disk sectors sys h s step_no Hinv Hready Hhead)
    as (txns & tlb & ic & fetched & tf & Hmatch & Hsafe & Hnone).
  pose proof Hinv as (Hreach & _ & Hboundary).
  pose proof Hready as (Hwait & _).
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (_ & _ & _ & _ & _ & Hepc & Hsd & Hmachine & Hvec & _).
  destruct (scalar_exact_board_ebreak_typed_ram_round
    initial_ram disk sectors sys h s step_no txns tlb ic fetched tf
    Hinv Hwait Hnone Hepc Hsd (fun _ => Hmachine) (Hvec 3) Hmatch Hsafe)
    as (sys' & h' & final & trace & observation & Hhart & _ & -> & Hround & Hrun).
  exists sys', h', final, trace, txns, tlb, ic.
  split; [exact Hhart|].
  econstructor; [exact Hrun|exact Hround|constructor].
Qed.
