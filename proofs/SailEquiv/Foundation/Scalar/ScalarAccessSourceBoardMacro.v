(** * Lifting a RAM-only source macro to a real Sail board schedule *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Sv39 Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacro SeqMacroOutcome StoreBuffer.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_source_board_ram sys ram :=
  BuildSysState (sys_harts sys) (sys_rom sys) ram (sys_clint sys)
    (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys).

Definition scalar_source_board Hart sys ram :=
  BuildSysState (<[0%nat := Hart]> (sys_harts sys)) (sys_rom sys) ram (sys_clint sys)
    (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys).

Definition scalar_source_board_tick sys :=
  BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (clint_tick (sys_clint sys))
    (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys).

Definition scalar_source_single_hart (sys : SysState) :=
  forall hid, hid <> 0%nat -> sys_harts sys !! hid = None.

Definition scalar_ram_macro_requests board (trace : list BusTxn) : Prop :=
  Forall (fun t =>
    req_in_range (vb_ram_base board) (vb_ram_size board) (fst t) = true /\
    match fst t with BusAMO _ _ _ _ => False | _ => True end) trace.

Definition scalar_source_ram_route_agrees board : Prop :=
  forall trace sys ram,
    scalar_source_single_hart sys ->
    scalar_ram_macro_requests board trace ->
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) trace (sys_ram sys) ram ->
    bus_txns_step (bus_route_step board (MasterHart 0)) trace sys (scalar_source_board_ram sys ram).

Section SourceBoardSchedule.
  Context `{FloatOps}.
  Context (ram_size : Z).
  Local Notation board := (sail_rva20s64_board_config ram_size).
  Local Notation silent := (fun sys sys' => sys_step board sys EvSilent sys').
  Local Notation silent_steps := (clos_refl_trans SysState silent).
  Local Notation cfg := (board_to_platform_cfg board 0%nat).
  Local Notation ram_bus := (ram_bus_step (vb_ram_base board) (vb_ram_size board)).
  Hypothesis Hroute : scalar_source_ram_route_agrees board.

  Local Lemma scalar_source_board_has_hart sys h ram :
    sys_harts (scalar_source_board h sys ram) !! 0%nat = Some h.
  Proof. apply lookup_insert_eq. Qed.

  Local Lemma scalar_source_board_hart_unique sys h ram :
    scalar_source_single_hart sys -> scalar_source_single_hart (scalar_source_board h sys ram).
  Proof.
    intros Hsingle hid Hne. change (<[0%nat := h]> (sys_harts sys) !! hid = None).
    rewrite lookup_insert_ne by congruence. now apply Hsingle.
  Qed.

  Local Lemma scalar_source_board_overwrite h1 h2 sys ram1 ram2 :
    scalar_source_board h2 (scalar_source_board h1 sys ram1) ram2 =
    scalar_source_board h2 sys ram2.
  Proof. unfold scalar_source_board. simpl. now rewrite insert_insert. Qed.

  Local Lemma scalar_source_board_commit_existing h sys :
    sys_harts sys !! 0%nat = Some h ->
    scalar_source_board h sys (sys_ram sys) = sys.
  Proof.
    intro Hhart. unfold scalar_source_board. rewrite insert_id by exact Hhart.
    now destruct sys.
  Qed.

  Local Lemma scalar_sail_board_paired_step sys h h' event next_ram :
    scalar_source_single_hart sys ->
    sys_harts sys !! 0%nat = Some h ->
    hart_step_direct cfg (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) h event h' ->
    scalar_ram_macro_requests board (hart_event_txns event) ->
    bus_txns_step ram_bus (hart_event_txns event) (sys_ram sys) next_ram ->
    sys_step board sys EvSilent (scalar_source_board h' sys next_ram).
  Proof.
    intros Hsingle Hhart Hstep Hrequests Hbus. destruct event.
    - change (bus_txns_step ram_bus [] (sys_ram sys) next_ram) in Hbus.
      inversion Hbus; subst. eapply Sys_HartInternal; eassumption.
    - eapply Sys_HartBus with (hid := 0%nat) (sys1 := scalar_source_board_ram sys next_ram).
      + exact Hhart.
      + exact Hstep.
      + eapply Hroute; eassumption.
  Qed.

  Local Lemma scalar_sail_board_store_buffer_schedule sys h entries next_ram :
    scalar_source_single_hart sys ->
    sys_harts sys !! 0%nat = Some h ->
    hart_sbuf h = entries ->
    scalar_ram_macro_requests board (map drain_txn entries) ->
    bus_txns_step ram_bus (map drain_txn entries) (sys_ram sys) next_ram ->
    silent_steps sys (scalar_source_board (set_sbuf h []) sys next_ram).
  Proof.
    revert sys h next_ram.
    induction entries as [|entry rest IH]; intros sys h next_ram Hsingle Hhart Hbuffer Hrequests Hbus.
    - simpl in Hbus. inversion Hbus; subst.
      replace (set_sbuf h []) with h by (destruct h; simpl in Hbuffer; subst; reflexivity).
      rewrite scalar_source_board_commit_existing by exact Hhart. apply rt_refl.
    - simpl in Hrequests, Hbus.
      inversion Hrequests as [|txn txns Hreq Hreqs]; subst txn txns.
      inversion Hbus as [|req resp txns before middle final Hfirst Hrest]; subst.
      set (next_sys := scalar_source_board (set_sbuf h rest) sys middle).
      eapply rt_trans with (y := next_sys).
      + apply rt_step. unfold next_sys.
        eapply scalar_sail_board_paired_step with (event := HBus [drain_txn entry]);
          try eassumption.
        * eapply (StepUsing_SbufDrain translate_addr_direct HartEvent (fun _ ev => ev)).
          exact Hbuffer.
        * now constructor.
        * econstructor; [exact Hfirst|constructor].
      + rewrite <- scalar_source_board_overwrite with (h1 := set_sbuf h rest) (ram1 := middle).
        change (silent_steps next_sys
          (scalar_source_board (set_sbuf (set_sbuf h rest) []) next_sys next_ram)).
        apply IH; try assumption.
        * now apply scalar_source_board_hart_unique.
        * apply scalar_source_board_has_hart.
        * reflexivity.
  Qed.

  Theorem scalar_sail_board_source_macro_realizes_sys_steps sys h h' observation next_ram :
    scalar_source_single_hart sys ->
    sys_harts sys !! 0%nat = Some h ->
    scalar_ram_macro_requests board (macro_bus_trace observation) ->
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) ram_bus h (sys_ram sys) observation h' next_ram ->
    silent_steps sys (scalar_source_board_tick (scalar_source_board h' sys next_ram)).
  Proof.
    intros Hsingle Hhart Hrequests Hmacro.
    inversion Hmacro as [initial initial_ram outcome event h1 ram1 ram2 Hempty Hboundary Hbus Hdrain].
    subst initial initial_ram observation h' next_ram.
    simpl in Hrequests. apply Forall_app in Hrequests as [Hboundary_reqs Hdrain_reqs].
    assert (Herased : hart_boundary_action_using cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) translate_addr_direct h event h1)
      by (eapply hart_boundary_action_outcome_erase; eassumption).
    apply hart_boundary_action_using_sound in Herased.
    set (body_sys := scalar_source_board h1 sys ram1).
    eapply rt_trans with (y := body_sys).
    - apply rt_step. unfold body_sys. eapply scalar_sail_board_paired_step; eassumption.
    - eapply rt_trans with (y := scalar_source_board (set_sbuf h1 []) sys ram2).
      + rewrite <- scalar_source_board_overwrite with (h1 := h1) (ram1 := ram1).
        change (silent_steps body_sys (scalar_source_board (set_sbuf h1 []) body_sys ram2)).
        eapply scalar_sail_board_store_buffer_schedule; try eassumption.
        * now apply scalar_source_board_hart_unique.
        * apply scalar_source_board_has_hart.
        * reflexivity.
      + apply rt_step. apply Sys_ClintTick.
  Qed.
End SourceBoardSchedule.
