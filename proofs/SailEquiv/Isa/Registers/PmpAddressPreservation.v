(** * PMP address legality at reachable hart and board boundaries *)
From Stdlib Require Import List ZArith Bool Relations.Relation_Operators.
From stdpp Require Import base decidable gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacro Sv39EquivPmpScan MisaPreservation.

Import ListNotations.
Open Scope Z_scope.

Definition hart_pmp_addresses_legal (h : HartState) : Prop :=
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)).

Local Ltac solve_pmp_csr_write Hwrite Hlegal :=
  lazymatch type of Hwrite with
  | Some _ = Some _ =>
      inversion Hwrite; subst; cbn [dirty_fs csr_pmp];
      first [exact Hlegal
            | apply sv39_pmp_addresses_legal_cfg_write; exact Hlegal
            | apply sv39_pmp_addresses_legal_addr_write; exact Hlegal]
  | None = Some _ => discriminate Hwrite
  | (if ?cond then _ else _) = Some _ =>
      destruct cond; cbn beta iota zeta in Hwrite; solve_pmp_csr_write Hwrite Hlegal
  | _ =>
      match goal with p : positive |- _ =>
        destruct p; cbn beta iota zeta in Hwrite; solve_pmp_csr_write Hwrite Hlegal
      end
  end.

Lemma csr_write_preserves_pmp_addresses cs priv addr v cs' :
  csr_write cs priv addr v = Some cs' ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs').
Proof.
  intros Hwrite Hlegal. unfold csr_write in Hwrite.
  destruct (csr_is_readonly addr || negb (priv_le (csr_min_priv addr) priv))%bool;
    try discriminate Hwrite.
  destruct (bv_unsigned addr) as [|p|p]; cbn beta iota zeta in Hwrite;
    solve_pmp_csr_write Hwrite Hlegal.
Qed.

Local Lemma apply_trap_preserves_pmp h is_irq code tval :
  csr_pmp (hart_csr (apply_trap h is_irq code tval)) = csr_pmp (hart_csr h).
Proof.
  unfold apply_trap, take_trap. cbn beta zeta.
  destruct (_ && _); reflexivity.
Qed.

Local Lemma step_waiting_wfi_preserves_pmp irqs mtime h :
  csr_pmp (hart_csr (step_waiting_wfi irqs mtime h)) = csr_pmp (hart_csr h).
Proof.
  unfold step_waiting_wfi.
  destruct (bool_decide _), (irq_exit_wfi irqs), (wfi_tw_fault h);
    try reflexivity; apply apply_trap_preserves_pmp.
Qed.

Local Lemma accrue_fflags_preserves_pmp cs flags :
  csr_pmp (accrue_fflags cs flags) = csr_pmp cs.
Proof. unfold accrue_fflags. cbn beta zeta. destruct (bool_decide _); reflexivity. Qed.

Local Lemma csr_latch_preserves_pmp addr mtime before after :
  csr_pmp (csr_latch_stip_on_stce_disable addr mtime before after) = csr_pmp after.
Proof. unfold csr_latch_stip_on_stce_disable. destruct (_ && _); reflexivity. Qed.

Theorem hart_step_using_preserves_pmp_addresses `{FloatOps}
    translate E (emit : HartOutcome -> HartEvent -> E) cfg irqs mtime h ev h' :
  hart_step_using translate E emit cfg irqs mtime h ev h' ->
  hart_pmp_addresses_legal h ->
  hart_pmp_addresses_legal h'.
Proof.
  intro Hstep. unfold hart_pmp_addresses_legal.
  destruct Hstep; intro Hlegal; try exact Hlegal;
    try solve [now rewrite apply_trap_preserves_pmp];
    try solve [now rewrite step_waiting_wfi_preserves_pmp].
  all: try solve [unfold enter_wfi; destruct (cfg_wfi_is_nop cfg); exact Hlegal].
  all: try solve [unfold exec_mret, exec_sret; cbn beta zeta; exact Hlegal].
  all: try unfold h2 in *; try unfold h1 in *.
  all: cbn [retire_to retire_csr_to set_pc set_csr set_tlb set_icache
    set_sbuf set_reservation set_wait write_freg bump_counters bump_counters_with
    set_counters hart_csr csr_pmp];
    repeat rewrite MisaPreservation.write_xreg_preserves_csr;
    cbn [set_csr hart_csr csr_pmp];
    rewrite ?accrue_fflags_preserves_pmp;
    try exact Hlegal.
  all: match goal with
  | Hwrite : (if ?do_write then csr_write _ _ _ _ = Some _ else _) |- _ =>
      try unfold after; destruct do_write; cbn beta iota zeta in *;
      rewrite ?csr_latch_preserves_pmp;
      first [eapply csr_write_preserves_pmp_addresses; eassumption
            | now rewrite Hwrite]
  end.
Qed.

Theorem hart_macro_preserves_pmp_addresses `{FloatOps} {B : Type}
    cfg irqs mtime (bus : BusSlaveRel B) translate h b txns h' b' :
  hart_seq_macro_step_using cfg irqs mtime bus translate h b txns h' b' ->
  hart_pmp_addresses_legal h ->
  hart_pmp_addresses_legal h'.
Proof.
  destruct 1 as [h b ev h1 b1 b2 Hempty Haction Hbus Hdrain].
  change (hart_pmp_addresses_legal h -> hart_pmp_addresses_legal h1).
  apply (hart_step_using_preserves_pmp_addresses translate HartEvent (fun _ event => event)
    cfg irqs mtime h ev h1).
  now apply hart_boundary_action_using_sound.
Qed.

Local Definition pmp_legal_hart_map (harts : gmap nat HartState) : Prop :=
  forall hid h, harts !! hid = Some h -> hart_pmp_addresses_legal h.

Definition sys_pmp_addresses_legal (sys : SysState) : Prop :=
  pmp_legal_hart_map (sys_harts sys).

Local Lemma pmp_legal_hart_map_insert harts hid h :
  pmp_legal_hart_map harts ->
  hart_pmp_addresses_legal h ->
  pmp_legal_hart_map (<[hid := h]> harts).
Proof.
  intros Hmap Hh k hk Hlookup. apply lookup_insert_Some in Hlookup.
  destruct Hlookup as [[_ ->] | [_ Hlookup]]; [exact Hh | eapply Hmap; eassumption].
Qed.

Local Lemma snoop_hart_preserves_pmp bcfg master req hid h :
  csr_pmp (hart_csr (snoop_hart_reservation bcfg master req hid h)) =
  csr_pmp (hart_csr h).
Proof.
  unfold snoop_hart_reservation.
  destruct (bus_req_write_range req) as [[pa n] |]; [|reflexivity].
  destruct master, req; cbn beta iota zeta;
    repeat (match goal with |- context [if ?c then _ else _] => destruct c end);
    destruct (hart_reservation h); cbn beta iota;
    try destruct (rsrv_overlaps _ _ _ _); reflexivity.
Qed.

Local Lemma bus_route_preserves_pmp_addresses board master req resp sys sys' :
  bus_route_step board master req sys resp sys' ->
  sys_pmp_addresses_legal sys ->
  sys_pmp_addresses_legal sys'.
Proof.
  intro Hroute. destruct Hroute; intro Hlegal; try exact Hlegal.
  destruct resp; try exact Hlegal.
  intros hid h Hlookup.
  change (snoop_all_harts board master req (sys_harts sys) !! hid = Some h) in Hlookup.
  unfold snoop_all_harts in Hlookup. rewrite map_lookup_imap in Hlookup.
  destruct (sys_harts sys !! hid) as [before|] eqn:Hbefore; cbn in Hlookup;
    try discriminate Hlookup.
  injection Hlookup as <-.
  unfold hart_pmp_addresses_legal. rewrite snoop_hart_preserves_pmp.
  now apply (Hlegal hid before Hbefore).
Qed.

Local Lemma bus_txns_preserve_pmp_addresses board master txns sys sys' :
  bus_txns_step (bus_route_step board master) txns sys sys' ->
  sys_pmp_addresses_legal sys ->
  sys_pmp_addresses_legal sys'.
Proof.
  induction 1; intro Hlegal; [exact Hlegal|].
  apply IHbus_txns_step. eapply bus_route_preserves_pmp_addresses; eassumption.
Qed.

Local Lemma board_hart_step_preserves_pmp_addresses `{FloatOps}
    board hid sys h ev h' :
  board_hart_step board hid sys h ev h' ->
  hart_pmp_addresses_legal h ->
  hart_pmp_addresses_legal h'.
Proof.
  unfold board_hart_step. destruct (vb_sail_profile board); intro Hstep;
    eapply hart_step_using_preserves_pmp_addresses; exact Hstep.
Qed.

Theorem sys_step_preserves_pmp_addresses `{FloatOps} board sys ev sys' :
  sys_step board sys ev sys' ->
  sys_pmp_addresses_legal sys ->
  sys_pmp_addresses_legal sys'.
Proof.
  intro Hstep.
  destruct Hstep as
    [sys hid h h' Hlookup Hhart
    |sys hid h h' txns sys1 Hlookup Hhart Hbus
    |sys req resp blk' sys1 Hprofile Hdma Hbus
    |sys b uart' Hprofile Htx
    |sys b uart' Hprofile Hrx
    |sys]; intro Hlegal.
  - apply pmp_legal_hart_map_insert; [exact Hlegal |].
    eapply board_hart_step_preserves_pmp_addresses;
      [exact Hhart | now apply (Hlegal hid h Hlookup)].
  - apply pmp_legal_hart_map_insert.
    + eapply bus_txns_preserve_pmp_addresses; eassumption.
    + eapply board_hart_step_preserves_pmp_addresses;
        [exact Hhart | now apply (Hlegal hid h Hlookup)].
  - change (sys_pmp_addresses_legal sys1).
    eapply bus_route_preserves_pmp_addresses; eassumption.
  - exact Hlegal.
  - exact Hlegal.
  - exact Hlegal.
Qed.

Lemma reset_hart_pmp_addresses_legal pc dtb hid :
  hart_pmp_addresses_legal (init_hart_state pc dtb hid).
Proof. apply sv39_pmp_addresses_legal_init. Qed.

Lemma reset_system_pmp_addresses_legal board pc dtb ram disk sectors :
  sys_pmp_addresses_legal (init_sys_state board pc dtb ram disk sectors).
Proof.
  change (pmp_legal_hart_map
    (init_harts_map (vb_num_harts board) pc (Z_to_bv 64 (vb_dtb_addr board)))).
  generalize (vb_num_harts board) as n. intro n.
  induction n as [|n IH].
  - intros hid h Hlookup.
    change ((∅ : gmap nat HartState) !! hid = Some h) in Hlookup.
    rewrite lookup_empty in Hlookup. discriminate.
  - cbn [init_harts_map]. apply pmp_legal_hart_map_insert.
    + exact IH.
    + apply reset_hart_pmp_addresses_legal.
Qed.

Theorem reachable_system_pmp_addresses_legal `{FloatOps} board
    pc dtb ram disk sectors sys :
  clos_refl_trans SysState (fun before after => exists ev, sys_step board before ev after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  sys_pmp_addresses_legal sys.
Proof.
  intro Hsteps.
  assert (Hinitial := reset_system_pmp_addresses_legal board pc dtb ram disk sectors).
  revert Hinitial.
  induction Hsteps as [before after [ev Hstep] | before | before middle after _ IH1 _ IH2];
    intro Hlegal.
  - eapply sys_step_preserves_pmp_addresses; eassumption.
  - exact Hlegal.
  - now apply IH2, IH1.
Qed.
