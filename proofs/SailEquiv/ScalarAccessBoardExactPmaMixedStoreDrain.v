(** * Silent board drain after a store with a device prefix *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import StoreBuffer SeqMacroOutcome
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace.
Import ListNotations.
Open Scope Z_scope.

Section StoreDrain.
Context `{FloatOps}.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition silent := fun sys sys' => sys_step board sys EvSilent sys'.

Lemma scalar_exact_board_store_buffer_schedule sys h entries next_ram :
  scalar_source_single_hart sys ->
  sys_harts sys !! 0%nat = Some h ->
  hart_sbuf h = entries ->
  bus_txns_step ram_bus (map drain_txn entries) (sys_ram sys) next_ram ->
  clos_refl_trans SysState silent sys (scalar_source_board (set_sbuf h []) sys next_ram).
Proof.
  revert sys h next_ram.
  induction entries as [|entry rest IH]; intros sys h next_ram Hsingle Hhart Hbuffer Hbus.
  - simpl in Hbus. inversion Hbus; subst.
    replace (set_sbuf h []) with h by (destruct h; simpl in Hbuffer; subst; reflexivity).
    unfold scalar_source_board. rewrite insert_id by exact Hhart.
    destruct sys. apply rt_refl.
  - pose proof (scalar_successful_ram_transactions_routable board (map drain_txn (entry :: rest))
      (sys_ram sys) next_ram (scalar_drain_trace_succeeds (entry :: rest)) Hbus) as Hrequests.
    simpl in Hrequests, Hbus.
    inversion Hrequests as [|txn txns Hreq Hreqs]; subst txn txns.
    inversion Hbus as [|req resp txns before middle final Hfirst Hrest]; subst.
    set (next_sys := scalar_source_board (set_sbuf h rest) sys middle).
    eapply rt_trans with (y := next_sys).
    + apply rt_step. unfold silent, next_sys, scalar_source_board.
      eapply Sys_HartBus with (hid := 0%nat) (sys1 := scalar_source_board_ram sys middle).
      * exact Hhart.
      * eapply (StepUsing_SbufDrain translate_addr_direct HartEvent (fun _ ev => ev)).
        exact Hbuffer.
      * apply (scalar_sail_board_ram_trace_routes 0x80000000 [drain_txn entry] sys middle Hsingle).
        -- now constructor.
        -- econstructor; [exact Hfirst|constructor].
    + assert (Hnext : clos_refl_trans SysState silent next_sys
        (scalar_source_board (set_sbuf (set_sbuf h rest) []) next_sys next_ram)).
      { apply IH.
        - intros hid Hhid.
          change (<[0%nat := set_sbuf h rest]> (sys_harts sys) !! hid = None).
          rewrite lookup_insert_ne by congruence. now apply Hsingle.
        - apply lookup_insert_eq.
        - reflexivity.
        - exact Hrest. }
      assert (Hoverwrite : scalar_source_board (set_sbuf (set_sbuf h rest) []) next_sys next_ram =
        scalar_source_board (set_sbuf h []) sys next_ram).
      { unfold next_sys, scalar_source_board. simpl. rewrite insert_insert.
        destruct h; reflexivity. }
      now rewrite Hoverwrite in Hnext.
Qed.
End StoreDrain.
