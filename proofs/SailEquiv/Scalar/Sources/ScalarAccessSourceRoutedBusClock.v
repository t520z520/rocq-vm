(** The exact source endpoint of a routed hart action followed by a clock tick. *)
From Stdlib Require Import List.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.

Theorem scalar_source_framed_bus_clock `{FloatOps} board sys h h' txns routed :
  sys_harts sys !! 0%nat = Some h ->
  board_hart_step board 0%nat sys h (HBus txns) h' ->
  bus_txns_step (bus_route_step board (MasterHart 0%nat)) txns sys routed ->
  routed = sys ->
  let body := scalar_source_board h' sys (sys_ram sys) in
  sys_step board sys EvSilent body /\
  sys_step board body EvSilent (scalar_source_board_tick body).
Proof.
  intros Hhart Hstep Hroute ->.
  split.
  - eapply Sys_HartBus with (hid := 0%nat) (sys1 := sys); eassumption.
  - apply Sys_ClintTick.
Qed.
