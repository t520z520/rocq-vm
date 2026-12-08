(** * Clock inputs of one round appended to a waiting schedule *)
From Stdlib Require Import List PeanoNat ZArith.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SailBoardInputs
  ScalarAccessExactBoardWfiWaitingSchedule.

Import ListNotations.

Local Lemma scalar_wfi_sampled_times_snoc count clint :
  scalar_wfi_sampled_times (S count) clint =
    scalar_wfi_sampled_times count clint ++ [clint_mtime (Nat.iter count clint_tick clint)].
Proof.
  revert clint. induction count as [|count IH]; intro clint.
  - reflexivity.
  - change (clint_mtime clint :: scalar_wfi_sampled_times (S count) (clint_tick clint) =
      clint_mtime clint :: (scalar_wfi_sampled_times count (clint_tick clint) ++
        [clint_mtime (Nat.iter (S count) clint_tick clint)])).
    now rewrite IH, Nat.iter_succ_r.
Qed.

Theorem scalar_exact_board_source_waiting_schedule_next_clock_sample `{FloatOps}
    ram_size sys h inputs labels sysf hf step_no exit_wfi :
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs labels sysf hf ->
  map input_mtime (inputs ++ [sail_board_macro_input ram_size sysf step_no exit_wfi]) =
    scalar_wfi_sampled_times (S (length inputs)) (sys_clint sys).
Proof.
  intro Hsource.
  pose proof (scalar_exact_board_source_waiting_schedule_sampled_times
    _ _ _ _ _ _ _ Hsource) as Hsample.
  pose proof (scalar_exact_board_source_waiting_schedule_physical_state
    _ _ _ _ _ _ _ Hsource) as (Hclint & _ & _).
  rewrite map_app, Hsample, scalar_wfi_sampled_times_snoc.
  change (scalar_wfi_sampled_times (length inputs) (sys_clint sys) ++
    [clint_mtime (sys_clint sysf)] =
    scalar_wfi_sampled_times (length inputs) (sys_clint sys) ++
      [clint_mtime (Nat.iter (length inputs) clint_tick (sys_clint sys))]).
  now rewrite Hclint.
Qed.
