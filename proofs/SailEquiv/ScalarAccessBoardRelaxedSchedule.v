(** * Run a checked scalar Sail board chain with relaxed source translation *)
From Stdlib Require Import Relations Relation_Operators.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus
  SailScalarPhysicalBus MacroSchedule ScalarAccessBoardBoundary
  ScalarAccessBoardBoundaryComposition DirectRelaxedBoard.

Theorem scalar_board_macro_chain_in_relaxed_board `{FloatOps}
    board step_no sys h s sys' h' s' :
  vb_sail_profile board = true ->
  scalar_board_macro_execution_chain board step_no sys h s sys' h' s' ->
  R_scalar_board_boundary sys h s ->
  clos_refl_trans SysState (relaxed_sail_board_step board) sys sys' /\
  R_scalar_board_boundary sys' h' s' /\
  exists inputs boundaries,
    sail_macro_schedule (sail_scalar_physical_effects board)
      (fun input registers _ => macro_clock_inputs_agree input registers)
      s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
      inputs boundaries s' (mkSailPhysicalMemory (sys_rom sys') (sys_ram sys')).
Proof.
  intros Hprofile Hchain Hstart.
  destruct (scalar_board_macro_execution_chain_sound board step_no sys h s sys' h' s'
    Hchain Hstart) as (Hdirect & Hfinal).
  split.
  - now apply sail_board_silent_schedule_in_relaxed_board.
  - split; [exact Hfinal|].
    now apply (scalar_board_macro_execution_chain_sail_schedule board step_no sys h s sys' h' s').
Qed.
