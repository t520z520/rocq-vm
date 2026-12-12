(** Execute the FIFO drain after an actual exact-board RAM bus action. *)
From Stdlib Require Import List ZArith Lia Relations.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacro SeqMacroOutcome StoreBuffer
  RamDrain ScalarAccessSourceRoutedRamBusMacro ScalarAccessSourceBoardMacro
  ScalarAccessExactBoardRamRouteTraceFrame ScalarAccessExactBoardRoutedRamBusMacroSchedule.

Import ListNotations.
Open Scope Z_scope.

Section ExactBoardRamCommit.
Context `{FloatOps}.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition route := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step 0x80000000 0x80000000.

Theorem scalar_exact_board_routed_ram_bus_commit sys h body route_body txns :
  scalar_source_single_hart sys ->
  sys_harts sys !! 0%nat = Some h ->
  hart_sbuf h = [] ->
  board_hart_step board 0%nat sys h (HBus txns) body ->
  Forall (fun t => req_in_range 0x80000000 0x80000000 (fst t) = true) txns ->
  bus_txns_step route txns sys route_body ->
  Forall (fun e => range_contains 0x80000000 0x80000000 (sb_addr e) W1 = true)
    (hart_sbuf body) ->
  let ram_final := commit_buffer (sys_ram route_body) (hart_sbuf body) in
  exists outcome,
    hart_labeled_macro_step translate_addr_direct
      (board_to_platform_cfg board 0%nat) (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) ram_bus h (sys_ram sys)
      (mkHartMacroObservation outcome
        (txns ++ map drain_txn (hart_sbuf body)))
      (set_sbuf body []) ram_final /\
    clos_refl_trans SysState
      (fun s s' => sys_step board s EvSilent s') sys
      (scalar_source_board_tick (scalar_source_board (set_sbuf body []) sys ram_final)).
Proof.
  intros Hsingle Hhart Hempty Hbody Hbody_range Hbody_route Hrange ram_final.
  set (after_body := BuildSysState (<[0%nat := body]> (sys_harts route_body))
    (sys_rom route_body) (sys_ram route_body) (sys_clint route_body)
    (sys_plic route_body) (sys_uart route_body) (sys_blk route_body) (sys_sig route_body)).
  destruct (scalar_exact_board_ram_hartbus_replacement_frame
    0x80000000 sys route_body body txns ltac:(lia) Hsingle Hbody_range Hbody_route)
    as (ram_body & Hdirect & Hframe).
  assert (Hsingle' : scalar_source_single_hart after_body).
  { destruct Hframe as (_ & _ & _ & _ & _ & _ & _ & _ & Hsupport).
    exact Hsupport. }
  assert (Hdrain_range :
    Forall (fun t => req_in_range 0x80000000 0x80000000 (fst t) = true)
      (map drain_txn (hart_sbuf body))).
  { induction Hrange as [|e es Hr _ IH]; simpl; constructor; assumption. }
  pose proof (ScalarAccessExactBoardRoutedRamBusMacroSchedule.scalar_route_agrees_for_no_amo
    _ after_body ram_final Hsingle'
    (ScalarAccessExactBoardRoutedRamBusMacroSchedule.scalar_drain_range_implies_ram_requests
      _ Hdrain_range)
    (commit_drains_in_ram 0x80000000 0x80000000 (sys_ram route_body)
      (hart_sbuf body) Hrange)) as Hdrain.
  exact (scalar_exact_board_routed_ram_bus_macro_schedule sys h body route_body
    _ txns Hsingle Hhart Hempty Hbody Hbody_range Hbody_route Hdrain_range Hdrain).
Qed.

End ExactBoardRamCommit.
