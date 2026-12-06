(** * Lift RAM-only scalar bus traces to the one-hart Sail board router *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.Machine Require Import Virt.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_board_ram_req (req : BusReq) : Prop :=
  match req with
  | BusLoad _ _ _ => True
  | BusStore _ _ _ => True
  | BusAMO _ _ _ _ => False
  end.

Definition scalar_board_ram_txn (board : VirtBoardConfig) (txn : BusTxn) : Prop :=
  scalar_board_ram_req (fst txn) /\
  req_in_range (vb_ram_base board) (vb_ram_size board) (fst txn) = true.

Local Lemma scalar_snoop_hart0_ram_load_store bcfg req harts :
  scalar_board_ram_req req ->
  (forall hid, hid <> 0%nat -> harts !! hid = None) ->
  snoop_all_harts bcfg (MasterHart 0) req harts = harts.
Proof.
  intros Hreq Hsupport. unfold snoop_all_harts. apply map_eq. intros hid.
  rewrite map_lookup_imap.
  destruct (harts !! hid) as [h|] eqn:Hlookup.
  - destruct (Nat.eq_dec hid 0%nat) as [->|Hnonzero].
    + f_equal.
      destruct req; simpl in Hreq; try contradiction;
        cbn [snoop_hart_reservation bus_req_write_range].
      * reflexivity.
      * now rewrite Nat.eqb_refl.
    + specialize (Hsupport hid Hnonzero). rewrite Hsupport in Hlookup. discriminate.
  - reflexivity.
Qed.

Local Lemma scalar_sail_board_ram_route_request ram_size req sys resp ram' :
  (forall hid, hid <> 0%nat -> sys_harts sys !! hid = None) ->
  scalar_board_ram_req req ->
  req_in_range (vb_ram_base (sail_rva20s64_board_config ram_size))
    (vb_ram_size (sail_rva20s64_board_config ram_size)) req = true ->
  ram_bus_step (vb_ram_base (sail_rva20s64_board_config ram_size))
    (vb_ram_size (sail_rva20s64_board_config ram_size)) req (sys_ram sys) resp ram' ->
  bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0) req sys resp
    (BuildSysState (sys_harts sys) (sys_rom sys) ram' (sys_clint sys)
      (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)).
Proof.
  intros Hsupport Hreq Hrange Hram.
  unfold req_in_range in Hrange.
  destruct req; simpl in Hreq, Hrange; try contradiction.
  - inversion Hram; subst; try (cbn in *; congruence); clear Hram.
    pose proof (scalar_snoop_hart0_ram_load_store
      (sail_rva20s64_board_config ram_size) (BusLoad addr width kind) (sys_harts sys) I Hsupport)
      as Hsnoop.
    rewrite <- Hsnoop.
    eapply Route_RAM with (resp := BusOk (le_bytes_to_word64 bs)) (ram' := sys_ram sys).
    + exact H5.
    + econstructor; exact H5.
  - inversion Hram; subst; try (cbn in *; congruence); clear Hram.
    pose proof (scalar_snoop_hart0_ram_load_store
      (sail_rva20s64_board_config ram_size) (BusStore addr width data) (sys_harts sys) I Hsupport)
      as Hsnoop.
    rewrite <- Hsnoop.
    eapply Route_RAM with
      (resp := BusOk (Z_to_bv 64 0))
      (ram' := mem_write_bytes (sys_ram sys) addr (word_to_le_bytes width data)).
    + exact H5.
    + econstructor; exact H5.
Qed.

(** A repeated scalar RAM trace is a repeated real system bus trace when the
    source system has only hart zero. Each request is restricted to RAM and
    ordinary loads/stores; AMOs are handled by a separate reservation lemma. *)
Theorem scalar_sail_board_ram_txns_route_from_state ram_size txns sys ram0 ram' :
  (forall hid, hid <> 0%nat -> sys_harts sys !! hid = None) ->
  sys_ram sys = ram0 ->
  Forall (scalar_board_ram_txn (sail_rva20s64_board_config ram_size)) txns ->
  bus_txns_step
    (ram_bus_step (vb_ram_base (sail_rva20s64_board_config ram_size))
      (vb_ram_size (sail_rva20s64_board_config ram_size)))
    txns ram0 ram' ->
  bus_txns_step
    (bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0))
    txns sys
    (BuildSysState (sys_harts sys) (sys_rom sys) ram' (sys_clint sys)
      (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)).
Proof.
  intros Hsupport Hram0 Htxns Hbus. revert sys Hsupport Hram0 Htxns.
  induction Hbus; intros sys Hsupport Hram0 Htxns.
  - inversion Htxns; subst.
    destruct sys; simpl in *; subst; constructor.
  - inversion Htxns as [|[req' resp'] rest' Hhead Htail]; subst.
    simpl in Hhead. destruct Hhead as [Hreq Hrange].
    set (sys_mid := BuildSysState (sys_harts sys) (sys_rom sys) s1
      (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)).
    assert (Hroute : bus_route_step (sail_rva20s64_board_config ram_size)
      (MasterHart 0) req sys resp sys_mid).
    { unfold sys_mid. eapply scalar_sail_board_ram_route_request; eauto. }
    assert (Hsupport_mid : forall hid, hid <> 0%nat -> sys_harts sys_mid !! hid = None).
    { unfold sys_mid. exact Hsupport. }
    assert (Hram_mid : sys_ram sys_mid = s1) by reflexivity.
    specialize (IHHbus sys_mid Hsupport_mid Hram_mid Htail).
    econstructor; [exact Hroute | exact IHHbus].
Qed.

Corollary scalar_sail_board_ram_txns_route ram_size txns sys ram' :
  (forall hid, hid <> 0%nat -> sys_harts sys !! hid = None) ->
  Forall (scalar_board_ram_txn (sail_rva20s64_board_config ram_size)) txns ->
  bus_txns_step
    (ram_bus_step (vb_ram_base (sail_rva20s64_board_config ram_size))
      (vb_ram_size (sail_rva20s64_board_config ram_size)))
    txns (sys_ram sys) ram' ->
  bus_txns_step
    (bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0))
    txns sys
    (BuildSysState (sys_harts sys) (sys_rom sys) ram' (sys_clint sys)
      (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)).
Proof.
  intros Hsupport Htxns Hbus. eapply scalar_sail_board_ram_txns_route_from_state;
    [exact Hsupport | reflexivity | exact Htxns | exact Hbus].
Qed.
