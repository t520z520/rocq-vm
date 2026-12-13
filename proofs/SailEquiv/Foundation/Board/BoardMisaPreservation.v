(** * MISA preservation across source board steps and reachability *)
From Stdlib Require Import List ZArith Bool Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MisaPreservation DirectRelaxedHartStep.

Import ListNotations.
Open Scope Z_scope.

Definition sys_misa_hart_map (harts : gmap nat HartState) : Prop :=
  forall hid h, harts !! hid = Some h ->
    csr_misa (hart_csr h) = rva20s64_misa.

Definition sys_misa_profile (sys : SysState) : Prop :=
  sys_misa_hart_map (sys_harts sys).

Local Lemma direct_hart_step_preserves_misa `{FloatOps} cfg irqs mtime h ev h' :
  hart_step_direct cfg irqs mtime h ev h' ->
  csr_misa (hart_csr h') = csr_misa (hart_csr h).
Proof.
  intro Hdirect.
  destruct (direct_hart_step_in_relaxed_cache HartEvent (fun _ event => event)
    cfg irqs mtime h ev h' Hdirect) as (cache & Hrelaxed & _).
  pose proof (hart_step_preserves_misa cfg irqs mtime h ev (set_tlb h' cache) Hrelaxed) as Hmisa.
  unfold set_tlb in Hmisa. cbn [hart_csr] in Hmisa. exact Hmisa.
Qed.

Local Lemma board_hart_step_preserves_misa `{FloatOps} board hid sys h ev h' :
  board_hart_step board hid sys h ev h' ->
  csr_misa (hart_csr h') = csr_misa (hart_csr h).
Proof.
  unfold board_hart_step. destruct (vb_sail_profile board); intro Hstep.
  - eapply direct_hart_step_preserves_misa; exact Hstep.
  - eapply hart_step_preserves_misa; exact Hstep.
Qed.

Local Lemma snoop_hart_preserves_misa bcfg master req hid h :
  csr_misa (hart_csr (snoop_hart_reservation bcfg master req hid h)) =
  csr_misa (hart_csr h).
Proof.
  unfold snoop_hart_reservation.
  destruct (bus_req_write_range req) as [[pa n] |]; [|reflexivity].
  destruct master, req; cbn beta iota zeta;
    repeat (match goal with |- context [if ?c then _ else _] => destruct c end);
    destruct (hart_reservation h); cbn beta iota;
    try destruct (rsrv_overlaps _ _ _ _); reflexivity.
Qed.

Local Lemma sys_misa_hart_map_insert harts hid h :
  sys_misa_hart_map harts ->
  csr_misa (hart_csr h) = rva20s64_misa ->
  sys_misa_hart_map (<[hid := h]> harts).
Proof.
  intros Hmap Hh k hk Hlookup. apply lookup_insert_Some in Hlookup.
  destruct Hlookup as [[_ ->] | [_ Hlookup]]; [exact Hh | eapply Hmap; eassumption].
Qed.

Local Lemma snoop_all_harts_preserves_misa bcfg master req harts :
  sys_misa_hart_map harts ->
  sys_misa_hart_map (snoop_all_harts bcfg master req harts).
Proof.
  intros Hmap hid h Hlookup.
  change (snoop_all_harts bcfg master req harts !! hid = Some h) in Hlookup.
  unfold snoop_all_harts in Hlookup. rewrite map_lookup_imap in Hlookup.
  destruct (harts !! hid) as [before|] eqn:Hbefore; cbn in Hlookup;
    try discriminate Hlookup.
  injection Hlookup as <-. rewrite snoop_hart_preserves_misa.
  now apply (Hmap hid before Hbefore).
Qed.

Local Lemma bus_route_preserves_misa board master req resp sys sys' :
  bus_route_step board master req sys resp sys' ->
  sys_misa_profile sys -> sys_misa_profile sys'.
Proof.
  intro Hroute. destruct Hroute; intro Hprofile; try exact Hprofile.
  destruct resp; try exact Hprofile.
  unfold sys_misa_profile in *. cbn [sys_harts] in *.
  eapply snoop_all_harts_preserves_misa; exact Hprofile.
Qed.

Local Lemma bus_txns_preserve_misa board master txns sys sys' :
  bus_txns_step (bus_route_step board master) txns sys sys' ->
  sys_misa_profile sys -> sys_misa_profile sys'.
Proof.
  induction 1; intro Hprofile; [exact Hprofile|].
  apply IHbus_txns_step. eapply bus_route_preserves_misa; eassumption.
Qed.

Theorem sys_step_preserves_misa `{FloatOps} board sys ev sys' :
  sys_step board sys ev sys' ->
  sys_misa_profile sys -> sys_misa_profile sys'.
Proof.
  intro Hstep.
  destruct Hstep as
    [sys hid h h' Hlookup Hhart
    |sys hid h h' txns sys1 Hlookup Hhart Hbus
    |sys req resp blk' sys1 Hprofile Hdma Hbus
    |sys b uart' Hprofile Htx
    |sys b uart' Hprofile Hrx
    |sys]; intro Hmisa.
  - apply sys_misa_hart_map_insert; [exact Hmisa |].
    pose proof (board_hart_step_preserves_misa board hid sys h _ h' Hhart) as Hstep_misa.
    rewrite <- (Hmisa hid h Hlookup). exact Hstep_misa.
  - apply sys_misa_hart_map_insert.
    + eapply bus_txns_preserve_misa; eassumption.
    + pose proof (board_hart_step_preserves_misa board hid sys h _ h' Hhart) as Hstep_misa.
      rewrite <- (Hmisa hid h Hlookup). exact Hstep_misa.
  - change (sys_misa_profile sys1). eapply bus_route_preserves_misa; eassumption.
  - exact Hmisa.
  - exact Hmisa.
  - exact Hmisa.
Qed.

Lemma reset_hart_misa_profile pc dtb hid :
  csr_misa (hart_csr (init_hart_state pc dtb hid)) =
  rva20s64_misa.
Proof. reflexivity. Qed.

Lemma reset_system_misa_profile board pc dtb ram disk sectors :
  sys_misa_profile (init_sys_state board pc dtb ram disk sectors).
Proof.
  change (sys_misa_hart_map
    (init_harts_map (vb_num_harts board) pc (Z_to_bv 64 (vb_dtb_addr board)))).
  generalize (vb_num_harts board) as n. intro n.
  induction n as [|n IH].
  - intros hid h Hlookup.
    change ((∅ : gmap nat HartState) !! hid = Some h) in Hlookup.
    rewrite lookup_empty in Hlookup. discriminate.
  - cbn [init_harts_map]. apply sys_misa_hart_map_insert.
    + exact IH.
    + apply reset_hart_misa_profile.
Qed.

Theorem reachable_system_misa_profile `{FloatOps} board
    pc dtb ram disk sectors sys :
  clos_refl_trans SysState (fun before after => exists ev, sys_step board before ev after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  sys_misa_profile sys.
Proof.
  intro Hsteps. pose proof (reset_system_misa_profile board pc dtb ram disk sectors) as Hinit.
  revert Hinit. induction Hsteps as
    [before after [ev Hstep] | before | before middle after _ IH1 _ IH2]; intro Hmisa.
  - eapply sys_step_preserves_misa; eassumption.
  - exact Hmisa.
  - apply IH2. now apply IH1.
Qed.
