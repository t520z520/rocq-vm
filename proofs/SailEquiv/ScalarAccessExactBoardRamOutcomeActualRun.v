(** Transport a matched round to a separately supplied generated execution.
    The input policy need only agree at the candidate's waiting result. *)
From Stdlib Require Import ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailMacroTickResult.
From RocqVMProofs.SailEquiv Require Import SailRunDeterminism.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma.

Open Scope Z_scope.

Section ActualRun.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition handle := sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_ram_outcome_match_actual_run
    candidate actual sys h s waiting sys1 h1 s1 trace observation
    waiting' s1' mem1' trace' :
  input_step_no candidate = input_step_no actual ->
  input_exit_wait candidate = input_exit_wait actual ->
  input_tick candidate waiting = input_tick actual waiting ->
  scalar_exact_board_ram_outcome_round initial_ram disk sectors
    candidate sys h s waiting sys1 h1 s1 trace observation ->
  sail_macro_step handle (input_step_no candidate) (input_exit_wait candidate)
    (input_tick candidate) s (board_memory sys) waiting s1 (board_memory sys1) trace ->
  sail_macro_step handle (input_step_no actual) (input_exit_wait actual)
    (input_tick actual) s (board_memory sys) waiting' s1' mem1' trace' ->
  waiting' = waiting /\ s1' = s1 /\ mem1' = board_memory sys1 /\ trace' = trace /\
  scalar_exact_board_ram_outcome_round initial_ram disk sectors
    actual sys h s waiting' sys1 h1 s1' trace' observation.
Proof.
  intros Hstep Hexit Htick Hround Hcandidate Hactual.
  pose proof (sail_macro_step_preserves_policy_at_result
    handle (input_step_no candidate) (input_exit_wait candidate)
    (input_tick candidate) (input_tick actual)
    s (board_memory sys) waiting s1 (board_memory sys1) trace Htick Hcandidate) as Hrun.
  rewrite Hstep, Hexit in Hrun.
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Hactual Hrun) as (-> & -> & -> & ->).
  refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl _)))).
  destruct Hround as [Hsource Hobserved Hclock Hboundary Hcontrols].
  rewrite Hstep, Hexit in Hobserved.
  rewrite Hstep in Hclock.
  constructor; assumption.
Qed.

End ActualRun.
