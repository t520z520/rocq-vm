(** * Route successful RAM read-modify-write transactions through the one-hart board *)
From Stdlib Require Import List.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.

Import ListNotations.

Local Lemma scalar_snoop_retains_hart0_support board req harts :
  (forall hid, hid <> 0%nat -> harts !! hid = None) ->
  forall hid, hid <> 0%nat ->
    (snoop_all_harts board (MasterHart 0) req harts) !! hid = None.
Proof.
  intros Hsupport hid Hne. unfold snoop_all_harts.
  now rewrite map_lookup_imap, Hsupport by exact Hne.
Qed.

Lemma scalar_successful_ram_txns_route_with_snooping board sys txns ram :
  scalar_source_single_hart sys ->
  Forall (fun t : BusTxn => exists value, snd t = BusOk value) txns ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) txns
    (sys_ram sys) ram ->
  exists harts,
    (forall hid, hid <> 0%nat -> harts !! hid = None) /\
    bus_txns_step (bus_route_step board (MasterHart 0)) txns sys
      (BuildSysState harts (sys_rom sys) ram (sys_clint sys)
        (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)).
Proof.
  intros Hsingle Hsuccess Hbus. revert sys Hsingle Hsuccess Hbus.
  induction txns as [|[req resp] txns IH]; intros sys Hsingle Hsuccess Hbus.
  - inversion Hbus; subst. exists (sys_harts sys). split; [exact Hsingle|].
    destruct sys. constructor.
  - inversion Hsuccess as [|head rest [value Hvalue] Hsuccess_tail]; subst.
    cbn in Hvalue. subst resp.
    inversion Hbus as [|req' resp' txns' ram0 ram1 ram2 Hstep Htail]; subst.
    assert (Hrange : req_in_range (vb_ram_base board) (vb_ram_size board) req = true).
    { inversion Hstep; subst; assumption. }
    set (snooped := snoop_all_harts board (MasterHart 0) req (sys_harts sys)).
    set (middle := BuildSysState snooped (sys_rom sys) ram1 (sys_clint sys)
      (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)).
    assert (Hroute : bus_route_step board (MasterHart 0) req sys (BusOk value) middle).
    { now apply Route_RAM. }
    destruct (IH middle (scalar_snoop_retains_hart0_support board req _ Hsingle)
      Hsuccess_tail Htail) as (harts & Hsupport & Hrouted_tail).
    exists harts. split; [exact Hsupport|].
    econstructor; [exact Hroute|exact Hrouted_tail].
Qed.

Theorem scalar_sail_board_successful_ram_hart0_step `{FloatOps} board sys h next txns ram :
  scalar_source_single_hart sys ->
  sys_harts sys !! 0%nat = Some h ->
  board_hart_step board 0 sys h (HBus txns) next ->
  Forall (fun t : BusTxn => exists value, snd t = BusOk value) txns ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) txns
    (sys_ram sys) ram ->
  sys_step board sys EvSilent (scalar_source_board next sys ram).
Proof.
  intros Hsingle Hhart Hstep Hsuccess Hram.
  destruct (scalar_successful_ram_txns_route_with_snooping board sys txns ram
    Hsingle Hsuccess Hram) as (harts & Hsupport & Hroute).
  assert (Hoverride : <[0%nat := next]> harts = <[0%nat := next]> (sys_harts sys)).
  { apply map_eq. intros hid. destruct (Nat.eq_dec hid 0%nat) as [->|Hne].
    - now rewrite !lookup_insert_eq.
    - rewrite !lookup_insert_ne by congruence. now rewrite Hsupport, Hsingle. }
  unfold scalar_source_board. rewrite <- Hoverride.
  eapply Sys_HartBus with (sys1 := BuildSysState harts (sys_rom sys) ram (sys_clint sys)
    (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)); eassumption.
Qed.
