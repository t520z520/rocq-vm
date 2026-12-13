(** * Cold-reset register replay with a clock check on the observed rounds *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule MacroScheduleResultTicks ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessExactBoardRegisterInput ScalarAccessExactBoardRegisterReplaySynchronized
  ScalarAccessExactBoardRegisterReplayResultTick
  ScalarAccessExactBoardRegisterReplayTranslatedObserved.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Section ObservedExtensions.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_synchronized_register_schedule_with_translated_observations_and_actual_ticks_from_reset
    inputs rounds sf mf :
  let sys := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  sail_macro_schedule handle (fun i r m =>
    scalar_exact_board_register_translated_observed_admissible initial_ram disk sectors
      (scalar_exact_board_register_input r (input_step_no i)) r m /\
    (input_exit_wait i = false \/
      ST.register_lookup SailPostlude.sail_hart_state_reg r = ST.HART_ACTIVE tt))
    s mem inputs rounds sf mf ->
  Forall2 macro_input_ticks_at_result inputs rounds ->
  exists dst observations,
    scalar_exact_board_synchronized_register_schedule initial_ram disk sectors
      (sys, h) s mem inputs rounds observations dst sf mf.
Proof.
  intros sys h s mem Hrun Hticks.
  apply scalar_exact_board_synchronized_register_schedule_with_translated_observations_and_result_tick_from_reset.
  eapply sail_macro_schedule_strengthen_with_result_ticks; eassumption.
Qed.
End ObservedExtensions.
