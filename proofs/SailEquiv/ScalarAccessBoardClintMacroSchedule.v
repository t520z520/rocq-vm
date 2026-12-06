(** * One generated board load step followed by the Sail-profile timer tick *)
From Stdlib Require Import Relations Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.

Open Scope Z_scope.

(** A generated macro's bus event is the board's first system step. For a
    successful LOAD, the source boundary leaves no queued stores; the next
    system step advances the CLINT, matching the generated try_step clock
    postlude. The route trace itself may include RAM fetch/PTW reads and the
    final CLINT BusLoad. *)
Theorem scalar_sail_board_clint_load_macro_schedule `{FloatOps} ram_size sys h h_final txns :
  sys_harts sys !! 0%nat = Some h ->
  hart_sbuf h_final = [] ->
  board_hart_step (sail_rva20s64_board_config ram_size) 0%nat sys h
    (HBus txns) h_final ->
  bus_txns_step
    (bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0))
    txns sys sys ->
  clos_refl_trans SysState
    (fun before after => sys_step (sail_rva20s64_board_config ram_size)
      before EvSilent after)
    sys (scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys))).
Proof.
  intros Hhart Hempty Hstep Hbus.
  eapply rt_trans with (y := scalar_source_board h_final sys (sys_ram sys)).
  - apply rt_step. unfold scalar_source_board.
    eapply Sys_HartBus with (hid := 0%nat) (sys1 := sys); eassumption.
  - apply rt_step. apply Sys_ClintTick.
Qed.
