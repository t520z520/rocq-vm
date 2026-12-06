(** * Transfer a relaxed board safety invariant to a covered Sail schedule *)
From Stdlib Require Import ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge WfiBoundary MacroSchedule SailPhysicalBus
  SailScalarPhysicalBus ScalarAccessBoardInitialBare ScalarAccessBoardReservationProfile
  ScalarAccessBoardDispatchCoverage ScalarAccessBoardDispatchSchedule DirectRelaxedBoard.

Open Scope Z_scope.

Theorem scalar_sail_schedule_safety_from_relaxed_board `{FloatOps}
    (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z)
    (safe : ST.regstate -> SailPhysicalMemory -> Prop) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let reset := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  scalar_board_successful_fetch_coverage initial_ram disk sectors ->
  (forall sys h s,
    clos_refl_trans SysState (relaxed_sail_board_step board) reset sys ->
    R_scalar_board_reservation_boundary sys h s ->
    R_wfi_boundary h s ->
    safe s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))) ->
  forall admissible inputs boundaries final mem,
    (forall i s m, admissible i s m -> input_exit_wait i = false /\ macro_ticks_once i) ->
    sail_macro_schedule (sail_scalar_physical_effects board) admissible
      (scalar_board_reset_sail_state 0x80000000)
      (mkSailPhysicalMemory (sys_rom reset) (sys_ram reset)) inputs boundaries final mem ->
    safe final mem.
Proof.
  intros board reset Hcoverage Hsafe admissible inputs boundaries final mem Hinputs Hschedule.
  destruct (realize_scalar_schedule_from_fetch_dispatch initial_ram disk sectors Hcoverage
    admissible inputs boundaries final mem Hinputs Hschedule)
    as (sys & h & Hreachable & Hrelated & Hwaiting & Hmemory).
  rewrite Hmemory. exact (Hsafe sys h final Hreachable Hrelated Hwaiting).
Qed.
