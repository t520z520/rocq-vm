(** * EPC bit-zero invariant for source board harts *)
From Stdlib Require Import List ZArith Bool Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacro MisaPreservation DirectRelaxedHartStep
  IrqEquivSelect.

Import ListNotations.
Open Scope Z_scope.

Definition epc_bit0_clear (cs : CsrState) : Prop :=
  bv_bit (csr_mepc cs) 0 = false /\ bv_bit (csr_sepc cs) 0 = false.

Definition hart_epc_bit0_clear (h : HartState) : Prop :=
  epc_bit0_clear (hart_csr h).

Lemma legalize_epc_bit0_clear v : bv_bit (legalize_epc v) 0 = false.
Proof.
  unfold legalize_epc. rewrite bv_bit_and_64, bv_bit_not_64 by lia.
  change (andb (bv_bit v 0) false = false). now rewrite andb_false_r.
Qed.

Local Ltac solve_epc_csr_write Hwrite Hclear :=
  lazymatch type of Hwrite with
  | Some _ = Some _ =>
      inversion Hwrite; subst; cbn [csr_mepc csr_sepc];
      destruct Hclear as [Hm Hs]; split;
      [first [exact Hm | apply legalize_epc_bit0_clear]
      | first [exact Hs | apply legalize_epc_bit0_clear]]
  | None = Some _ => discriminate Hwrite
  | (if ?cond then _ else _) = Some _ =>
      destruct cond; cbn beta iota zeta in Hwrite; solve_epc_csr_write Hwrite Hclear
  | _ =>
      match goal with p : positive |- _ =>
        destruct p; cbn beta iota zeta in Hwrite; solve_epc_csr_write Hwrite Hclear
      end
  end.

Lemma csr_write_preserves_epc_bit0 cs priv addr v cs' :
  csr_write cs priv addr v = Some cs' ->
  epc_bit0_clear cs -> epc_bit0_clear cs'.
Proof.
  intros Hwrite Hclear. unfold csr_write in Hwrite.
  destruct (csr_is_readonly addr || negb (priv_le (csr_min_priv addr) priv))%bool;
    try discriminate Hwrite.
  destruct (bv_unsigned addr) as [|p|p]; cbn beta iota zeta in Hwrite;
    unfold epc_bit0_clear in *; solve_epc_csr_write Hwrite Hclear.
Qed.

Lemma apply_trap_preserves_epc_bit0 h is_irq code tval :
  epc_bit0_clear (hart_csr h) ->
  epc_bit0_clear (hart_csr (apply_trap h is_irq code tval)).
Proof.
  unfold epc_bit0_clear, apply_trap, take_trap.
  cbn beta zeta. intros [Hm Hs]. destruct (_ && _); cbn [hart_csr csr_mepc csr_sepc];
    split; try assumption; apply legalize_epc_bit0_clear.
Qed.

Local Lemma write_xreg_preserves_csr h r value :
  hart_csr (write_xreg h r value) = hart_csr h.
Proof. unfold write_xreg. destruct (bool_decide (bv_unsigned r = 0)); reflexivity. Qed.

Local Lemma counter_update_preserves_epc retired cs :
  epc_bit0_clear (bump_counters retired cs) <-> epc_bit0_clear cs.
Proof. reflexivity. Qed.

Local Lemma explicit_counter_update_preserves_epc cycle retired cs :
  epc_bit0_clear (bump_counters_with cycle retired cs) <-> epc_bit0_clear cs.
Proof. reflexivity. Qed.

Local Lemma accrue_fflags_preserves_epc cs flags :
  epc_bit0_clear (accrue_fflags cs flags) <-> epc_bit0_clear cs.
Proof. unfold accrue_fflags. destruct (bool_decide _); reflexivity. Qed.

Local Lemma csr_latch_preserves_epc addr mtime before after :
  epc_bit0_clear (csr_latch_stip_on_stce_disable addr mtime before after) <->
  epc_bit0_clear after.
Proof. unfold csr_latch_stip_on_stce_disable. destruct (_ && _); reflexivity. Qed.

Theorem hart_step_using_preserves_epc_bit0 `{FloatOps}
    translate E (emit : HartOutcome -> HartEvent -> E) cfg irqs mtime h ev h' :
  hart_step_using translate E emit cfg irqs mtime h ev h' ->
  hart_epc_bit0_clear h -> hart_epc_bit0_clear h'.
Proof.
  intro Hstep. unfold hart_epc_bit0_clear.
  destruct Hstep; intro Hclear; try exact Hclear;
    try solve [now apply apply_trap_preserves_epc_bit0];
    try solve [unfold step_waiting_wfi; destruct (bool_decide _), (irq_exit_wfi irqs),
      (wfi_tw_fault h); try exact Hclear; now apply apply_trap_preserves_epc_bit0].
  all: try solve [unfold enter_wfi; destruct (cfg_wfi_is_nop cfg); exact Hclear].
  all: try solve [unfold exec_mret, exec_sret; cbn beta zeta; exact Hclear].
  all: try unfold h2 in *; try unfold h1 in *.
  all: cbn [retire_to retire_csr_to set_pc set_csr set_tlb set_icache
    set_sbuf set_reservation set_wait write_freg bump_counters bump_counters_with
    set_counters hart_csr csr_mepc csr_sepc];
    repeat rewrite write_xreg_preserves_csr;
    cbn [set_csr hart_csr csr_mepc csr_sepc];
    rewrite ?counter_update_preserves_epc, ?explicit_counter_update_preserves_epc,
      ?accrue_fflags_preserves_epc;
    try exact Hclear.
  all: match goal with
  | Hwrite : (if ?do_write then csr_write _ _ _ _ = Some _ else _) |- _ =>
      try unfold after; destruct do_write; cbn beta iota zeta in *;
      rewrite ?csr_latch_preserves_epc;
      first [eapply csr_write_preserves_epc_bit0; [exact Hwrite | exact Hclear]
            | now rewrite Hwrite]
  end.
Qed.

Theorem hart_step_direct_preserves_epc_bit0 `{FloatOps} cfg irqs mtime h ev h' :
  hart_step_direct cfg irqs mtime h ev h' ->
  hart_epc_bit0_clear h -> hart_epc_bit0_clear h'.
Proof.
  intros Hdirect Hclear.
  eapply hart_step_using_preserves_epc_bit0; [exact Hdirect|exact Hclear].
Qed.

Definition epc_clear_hart_map (harts : gmap nat HartState) : Prop :=
  forall hid h, harts !! hid = Some h -> hart_epc_bit0_clear h.

Definition sys_epc_bit0_clear (sys : SysState) : Prop :=
  epc_clear_hart_map (sys_harts sys).

Local Lemma epc_clear_hart_map_insert harts hid h :
  epc_clear_hart_map harts -> hart_epc_bit0_clear h ->
  epc_clear_hart_map (<[hid := h]> harts).
Proof.
  intros Hmap Hh k hk Hlookup. apply lookup_insert_Some in Hlookup.
  destruct Hlookup as [[_ ->] | [_ Hlookup]]; [exact Hh | eapply Hmap; eassumption].
Qed.

Local Lemma snoop_hart_preserves_csr_epc bcfg master req hid h :
  hart_csr (snoop_hart_reservation bcfg master req hid h) = hart_csr h.
Proof.
  unfold snoop_hart_reservation.
  destruct (bus_req_write_range req) as [[pa n] |]; [|reflexivity].
  destruct master, req; cbn beta iota zeta;
    repeat (match goal with |- context [if ?c then _ else _] => destruct c end);
    destruct (hart_reservation h); cbn beta iota;
    try destruct (rsrv_overlaps _ _ _ _); reflexivity.
Qed.

Local Lemma snoop_all_harts_preserves_epc bcfg master req harts :
  epc_clear_hart_map harts ->
  epc_clear_hart_map (snoop_all_harts bcfg master req harts).
Proof.
  intros Hmap hid h Hlookup.
  change (snoop_all_harts bcfg master req harts !! hid = Some h) in Hlookup.
  unfold snoop_all_harts in Hlookup. rewrite map_lookup_imap in Hlookup.
  destruct (harts !! hid) as [before|] eqn:Hbefore; cbn in Hlookup;
    try discriminate Hlookup.
  injection Hlookup as <-. unfold hart_epc_bit0_clear in *.
  rewrite snoop_hart_preserves_csr_epc. now apply (Hmap hid before Hbefore).
Qed.

Local Lemma bus_route_preserves_epc_bit0 board master req resp sys sys' :
  bus_route_step board master req sys resp sys' ->
  sys_epc_bit0_clear sys -> sys_epc_bit0_clear sys'.
Proof.
  intro Hroute. destruct Hroute; intro Hclear; try exact Hclear.
  destruct resp; try exact Hclear.
  unfold sys_epc_bit0_clear in *. cbn [sys_harts] in *.
  eapply snoop_all_harts_preserves_epc; exact Hclear.
Qed.

Local Lemma bus_txns_preserve_epc_bit0 board master txns sys sys' :
  bus_txns_step (bus_route_step board master) txns sys sys' ->
  sys_epc_bit0_clear sys -> sys_epc_bit0_clear sys'.
Proof.
  induction 1; intro Hclear; [exact Hclear|].
  apply IHbus_txns_step. eapply bus_route_preserves_epc_bit0; eassumption.
Qed.

Local Lemma board_hart_step_preserves_epc_bit0 `{FloatOps} board hid sys h ev h' :
  board_hart_step board hid sys h ev h' ->
  hart_epc_bit0_clear h -> hart_epc_bit0_clear h'.
Proof.
  intro Hstep. unfold board_hart_step in Hstep.
  destruct (vb_sail_profile board); intro Hclear.
  - eapply hart_step_direct_preserves_epc_bit0; eassumption.
  - eapply hart_step_using_preserves_epc_bit0; eassumption.
Qed.

Theorem sys_step_preserves_epc_bit0 `{FloatOps} board sys ev sys' :
  sys_step board sys ev sys' -> sys_epc_bit0_clear sys -> sys_epc_bit0_clear sys'.
Proof.
  intro Hstep. destruct Hstep as
    [sys hid h h' Hlookup Hhart
    |sys hid h h' txns sys1 Hlookup Hhart Hbus
    |sys req resp blk' sys1 Hprofile Hdma Hbus
    |sys b uart' Hprofile Htx
    |sys b uart' Hprofile Hrx
    |sys]; intro Hclear.
  - apply epc_clear_hart_map_insert; [exact Hclear|].
    eapply board_hart_step_preserves_epc_bit0; [exact Hhart|].
    now apply (Hclear hid h Hlookup).
  - apply epc_clear_hart_map_insert.
    + eapply bus_txns_preserve_epc_bit0; eassumption.
    + eapply board_hart_step_preserves_epc_bit0; [exact Hhart|].
      now apply (Hclear hid h Hlookup).
  - change (sys_epc_bit0_clear sys1). eapply bus_route_preserves_epc_bit0; eassumption.
  - exact Hclear.
  - exact Hclear.
  - exact Hclear.
Qed.

Lemma reset_hart_epc_bit0_clear pc dtb hid :
  hart_epc_bit0_clear (init_hart_state pc dtb hid).
Proof. unfold hart_epc_bit0_clear, epc_bit0_clear. vm_compute. auto. Qed.

Lemma reset_system_epc_bit0_clear board pc dtb ram disk sectors :
  sys_epc_bit0_clear (init_sys_state board pc dtb ram disk sectors).
Proof.
  change (epc_clear_hart_map
    (init_harts_map (vb_num_harts board) pc (Z_to_bv 64 (vb_dtb_addr board)))).
  generalize (vb_num_harts board) as n. intro n. induction n as [|n IH].
  - intros hid h Hlookup. change ((∅ : gmap nat HartState) !! hid = Some h) in Hlookup.
    rewrite lookup_empty in Hlookup. discriminate.
  - cbn [init_harts_map]. apply epc_clear_hart_map_insert.
    + exact IH.
    + apply reset_hart_epc_bit0_clear.
Qed.

Theorem reachable_system_epc_bit0_clear `{FloatOps} board
    pc dtb ram disk sectors sys :
  clos_refl_trans SysState (fun before after => exists ev, sys_step board before ev after)
    (init_sys_state board pc dtb ram disk sectors) sys -> sys_epc_bit0_clear sys.
Proof.
  intro Hsteps. pose proof (reset_system_epc_bit0_clear board pc dtb ram disk sectors) as Hinit.
  revert Hinit. induction Hsteps as
    [before after [ev Hstep] | before | before middle after _ IH1 _ IH2]; intro Hclear.
  - eapply sys_step_preserves_epc_bit0; eassumption.
  - exact Hclear.
  - apply IH2. now apply IH1.
Qed.
