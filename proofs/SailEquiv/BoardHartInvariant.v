(** * Lifting local hart invariants through board scheduling and snoops *)
From Stdlib Require Import Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.

Definition board_harts_satisfy (P : HartState -> Prop) (harts : gmap nat HartState) : Prop :=
  forall hid h, harts !! hid = Some h -> P h.

Section BoardHartInvariant.
  Context (P : HartState -> Prop) (board : VirtBoardConfig).
  Hypothesis Hreservation : forall h rsrv, P h -> P (set_reservation h rsrv).

  Local Lemma board_harts_satisfy_insert harts hid h :
    board_harts_satisfy P harts -> P h ->
    board_harts_satisfy P (<[hid := h]> harts).
  Proof.
    intros Hmap Hh k old Hlookup. apply lookup_insert_Some in Hlookup.
    destruct Hlookup as [[_ ->] | [_ Hold]]; [exact Hh | eauto].
  Qed.

  Local Lemma snoop_hart_preserves_invariant master req hid h :
    P h -> P (snoop_hart_reservation board master req hid h).
  Proof.
    intro HP. unfold snoop_hart_reservation.
    destruct (bus_req_write_range req) as [[pa n] |]; [|exact HP].
    destruct master, req; cbn beta iota zeta;
      repeat (match goal with |- context [if ?c then _ else _] => destruct c end);
      destruct (hart_reservation h); cbn beta iota;
      try destruct (rsrv_overlaps _ _ _ _); first [exact HP | now apply Hreservation].
  Qed.

  Local Lemma bus_route_preserves_invariant master req resp sys sys' :
    bus_route_step board master req sys resp sys' ->
    board_harts_satisfy P (sys_harts sys) ->
    board_harts_satisfy P (sys_harts sys').
  Proof.
    intros Hroute HP. destruct Hroute; try exact HP.
    destruct resp; try exact HP.
    intros hid h Hlookup.
    change (snoop_all_harts board master req (sys_harts sys) !! hid = Some h) in Hlookup.
    unfold snoop_all_harts in Hlookup. rewrite map_lookup_imap in Hlookup.
    destruct (sys_harts sys !! hid) as [before|] eqn:Hbefore; cbn in Hlookup;
      try discriminate Hlookup.
    injection Hlookup as <-. apply snoop_hart_preserves_invariant.
    exact (HP hid before Hbefore).
  Qed.

  Local Lemma bus_txns_preserve_invariant master txns sys sys' :
    bus_txns_step (bus_route_step board master) txns sys sys' ->
    board_harts_satisfy P (sys_harts sys) ->
    board_harts_satisfy P (sys_harts sys').
  Proof.
    induction 1; intro HP; [exact HP|].
    apply IHbus_txns_step. eapply bus_route_preserves_invariant; eassumption.
  Qed.

  Context `{FloatOps}.
  Hypothesis Hlocal : forall hid sys h ev h',
    board_hart_step board hid sys h ev h' -> P h -> P h'.

  Theorem sys_step_preserves_hart_invariant sys event sys' :
    sys_step board sys event sys' ->
    board_harts_satisfy P (sys_harts sys) ->
    board_harts_satisfy P (sys_harts sys').
  Proof.
    intro Hstep. destruct Hstep as
      [sys hid h h' Hlookup Hhart
      |sys hid h h' txns sys1 Hlookup Hhart Hbus
      |sys req resp blk' sys1 Hprofile Hdma Hbus
      |sys b uart' Hprofile Htx
      |sys b uart' Hprofile Hrx
      |sys]; intro HP.
    - apply board_harts_satisfy_insert; [exact HP |].
      eapply Hlocal; [exact Hhart | exact (HP hid h Hlookup)].
    - apply board_harts_satisfy_insert.
      + eapply bus_txns_preserve_invariant; eassumption.
      + eapply Hlocal; [exact Hhart | exact (HP hid h Hlookup)].
    - change (board_harts_satisfy P (sys_harts sys1)).
      eapply bus_route_preserves_invariant; eassumption.
    - exact HP.
    - exact HP.
    - exact HP.
  Qed.

  Theorem reachable_board_harts_satisfy pc dtb ram disk sectors sys :
    (forall hid, P (init_hart_state pc (Z_to_bv 64 (vb_dtb_addr board)) hid)) ->
    clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
      (init_sys_state board pc dtb ram disk sectors) sys ->
    board_harts_satisfy P (sys_harts sys).
  Proof.
    intros Hreset Hsteps.
    assert (Hinitial : board_harts_satisfy P
        (init_harts_map (vb_num_harts board) pc (Z_to_bv 64 (vb_dtb_addr board)))).
    { induction (vb_num_harts board) as [|n IH].
      - intros hid h Hlookup.
        change ((∅ : gmap nat HartState) !! hid = Some h) in Hlookup.
        rewrite lookup_empty in Hlookup. discriminate.
      - cbn [init_harts_map]. apply board_harts_satisfy_insert; [exact IH | apply Hreset]. }
    change (board_harts_satisfy P (sys_harts (init_sys_state board pc dtb ram disk sectors)))
      in Hinitial.
    revert Hinitial. induction Hsteps as
      [before after [event Hstep] | before | before middle after _ IH1 _ IH2]; intro HP.
    - eapply sys_step_preserves_hart_invariant; eassumption.
    - exact HP.
    - apply IH2. now apply IH1.
  Qed.
End BoardHartInvariant.
