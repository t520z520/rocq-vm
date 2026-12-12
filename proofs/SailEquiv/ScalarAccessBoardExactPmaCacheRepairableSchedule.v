(** Mutable replay: each generated Sail node gets its own actual
    source round, followed by one silent I-cache repair before recursion. *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import RamWriteAdapter.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardMachinePmmFramedChain.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPointerMask.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import DirectRelaxedBoard.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaCacheRepairableRound.

Import ListNotations.
Open Scope Z_scope.

Section MutableRepairSchedule.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition full_boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Inductive scalar_exact_board_cache_repairable_schedule :
    SysState -> HartState -> ST.regstate ->
    list macro_input -> list (bool * ST.regstate * SailPhysicalMemory * list SailEvent) ->
    list HartMacroObservation -> SysState -> HartState -> Prop :=
| ScalarCacheRepairScheduleDone sys h s :
    scalar_exact_board_cache_repairable_schedule sys h s [] [] [] sys h
| ScalarCacheRepairScheduleNext sys h s i waiting sys1 h1 s1 trace observation
      sys2 h2 inputs boundaries observations sysf hf :
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s (board_memory sys) waiting s1 (board_memory sys1) trace ->
    board_memory sys1 = board_memory sys2 ->
    scalar_exact_board_cache_repairable_round initial_ram disk sectors
      i sys h s waiting sys1 h1 s1 trace observation ->
    sys_step board sys1 EvSilent sys2 ->
    full_boundary sys2 h2 s1 ->
    scalar_exact_board_cache_repairable_schedule sys2 h2 s1
      inputs boundaries observations sysf hf ->
    scalar_exact_board_cache_repairable_schedule sys h s (i :: inputs)
      ((waiting, s1, board_memory sys1, trace) :: boundaries)
      (observation :: observations) sysf hf.

Definition scalar_exact_board_cache_repairable_matcher
    (admissible : macro_input -> ST.regstate -> SailPhysicalMemory -> Prop) : Prop :=
  forall i sys h s waiting s1 mem1 trace,
    full_boundary sys h s ->
    scalar_pmm_disabled s PrivM ->
    admissible i s (board_memory sys) ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s (board_memory sys) waiting s1 mem1 trace ->
    exists sys1 h1 observation sys2 h2,
      mem1 = board_memory sys1 /\
      scalar_exact_board_cache_repairable_round initial_ram disk sectors
        i sys h s waiting sys1 h1 s1 trace observation /\
      sys_step board sys1 EvSilent sys2 /\
      board_memory sys1 = board_memory sys2 /\
      full_boundary sys2 h2 s1.

Theorem scalar_exact_board_typed_matcher_with_cache_repair admissible :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors admissible ->
  scalar_exact_board_cache_repairable_matcher admissible.
Proof.
  intros Hmatch i sys h s waiting s1 mem1 trace Hinv Hpmm Hadmit Hrun.
  destruct (Hmatch i sys h s waiting s1 mem1 trace Hinv Hpmm Hadmit Hrun)
    as (sys1 & h1 & observation & Hmem & Htyped).
  pose proof (scalar_exact_board_cache_repairable_of_typed initial_ram disk sectors
    i sys h s waiting sys1 h1 s1 trace observation Htyped) as Hround.
  destruct (scalar_exact_board_cache_repairable_round_relaxed initial_ram disk sectors
    i sys h s waiting sys1 h1 s1 trace observation Hround)
    as (sys2 & h2 & _ & Hrepair & Hinv2 & Hmem2).
  exists sys1, h1, observation, sys2, h2.
  exact (conj Hmem (conj Hround (conj Hrepair (conj (eq_sym Hmem2) Hinv2)))).
Qed.

Theorem scalar_exact_board_cache_repairable_schedule_relaxed
    sys h s inputs boundaries observations sysf hf :
  scalar_exact_board_cache_repairable_schedule
    sys h s inputs boundaries observations sysf hf ->
  clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf.
Proof.
  induction 1 as [sys h s | sys h s i waiting sys1 h1 s1 trace observation
    sys2 h2 inputs boundaries observations sysf hf Hrun Hmem Hround Hrepair Hinv Htail IH].
  - apply rt_refl.
  - destruct Hround as [_ _ [[Hmacro_path _ _] _] _ _].
    eapply rt_trans.
    + eapply rt_trans.
      * eapply sail_board_silent_schedule_in_relaxed_board; [reflexivity|exact Hmacro_path].
      * eapply sail_board_silent_step_in_relaxed_board; [reflexivity|exact Hrepair].
    + exact IH.
Qed.

Theorem scalar_exact_board_replay_cache_repairable_schedule
    admissible s mem inputs boundaries sf memf :
  scalar_exact_board_cache_repairable_matcher admissible ->
  sail_macro_schedule handle admissible s mem inputs boundaries sf memf ->
  forall sys h,
    mem = board_memory sys ->
    full_boundary sys h s ->
    scalar_pmm_disabled s PrivM ->
    exists sysf hf observations,
      scalar_exact_board_cache_repairable_schedule
        sys h s inputs boundaries observations sysf hf /\
      full_boundary sysf hf sf /\
      scalar_pmm_disabled sf PrivM /\
      memf = board_memory sysf /\
      clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf.
Proof.
  intro Hmatch.
  induction 1 as [s mem | s mem i waiting s1 mem1 trace inputs boundaries sf memf
    Hadmit Hrun Htail IH]; intros sys h Hmem Hinv Hpmm.
  - exists sys, h, []. split; [constructor|].
    split; [exact Hinv|]. split; [exact Hpmm|]. split; [exact Hmem|].
    apply rt_refl.
  - subst mem.
    destruct (Hmatch i sys h s waiting s1 mem1 trace Hinv Hpmm Hadmit Hrun)
      as (sys1 & h1 & observation & sys2 & h2 & Hmem1 & Hround & Hrepair & Hmem2 & Hinv2).
    pose proof Hround as [_ _ _ _ Hcontrols].
    pose proof (scalar_board_machine_pmm_disabled_of_controls s s1 Hcontrols Hpmm) as Hpmm1.
    assert (Htailmem : mem1 = board_memory sys2) by (transitivity (board_memory sys1); assumption).
    destruct (IH sys2 h2 Htailmem Hinv2 Hpmm1)
      as (sysf & hf & observations & Htail' & Hfinal & Hpmmf & Hmemf & _).
    assert (Hschedule : scalar_exact_board_cache_repairable_schedule sys h s
        (i :: inputs) ((waiting, s1, mem1, trace) :: boundaries)
        (observation :: observations) sysf hf).
    { rewrite Hmem1 in Hrun |- *.
      exact (ScalarCacheRepairScheduleNext sys h s i waiting sys1 h1 s1 trace
        observation sys2 h2 inputs boundaries observations sysf hf
        Hrun Hmem2 Hround Hrepair Hinv2 Htail'). }
    exists sysf, hf, (observation :: observations).
    exact (conj Hschedule (conj Hfinal (conj Hpmmf (conj Hmemf
      (scalar_exact_board_cache_repairable_schedule_relaxed _ _ _ _ _ _ _ _ Hschedule))))).
Qed.

End MutableRepairSchedule.
