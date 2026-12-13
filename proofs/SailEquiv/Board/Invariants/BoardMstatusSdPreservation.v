(** * Source mstatus.SD consistency at reachable board boundaries *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacro MisaPreservation DirectRelaxedHartStep
  IrqEquivSelect PrivEquiv_MretSret SailWordOps.

Import ListNotations.
Open Scope Z_scope.

Definition mstatus_sd_synced (cs : CsrState) : Prop :=
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs.

Definition hart_mstatus_sd_synced h : Prop :=
  mstatus_sd_synced (hart_csr h).

Lemma mstatus_sync_sd_idempotent ms :
  mstatus_sync_sd (mstatus_sync_sd ms) = mstatus_sync_sd ms.
Proof.
  unfold mstatus_sync_sd; cbn zeta. apply PrivEquiv_MretSret.bv_set_bit_noop.
  - unfold mstatus_SD_bit. lia.
  - rewrite bv_extract_13_2_set_bit, bv_bit_bv_set_bit by (unfold mstatus_SD_bit; lia).
    now rewrite N.eqb_refl.
Qed.

Local Ltac solve_sd_csr_write Hwrite Hsync :=
  lazymatch type of Hwrite with
  | Some _ = Some _ =>
      inversion Hwrite; subst; cbn [dirty_fs csr_mstatus];
      first [exact Hsync | apply mstatus_sync_sd_idempotent
            | unfold legalize_mstatus; apply mstatus_sync_sd_idempotent]
  | None = Some _ => discriminate Hwrite
  | (if ?cond then _ else _) = Some _ =>
      destruct cond; cbn beta iota zeta in Hwrite; solve_sd_csr_write Hwrite Hsync
  | _ =>
      match goal with p : positive |- _ =>
        destruct p; cbn beta iota zeta in Hwrite; solve_sd_csr_write Hwrite Hsync
      end
  end.

Lemma csr_write_preserves_mstatus_sd cs priv addr v cs' :
  csr_write cs priv addr v = Some cs' ->
  mstatus_sd_synced cs -> mstatus_sd_synced cs'.
Proof.
  intros Hwrite Hsync. unfold csr_write in Hwrite.
  destruct (csr_is_readonly addr || negb (priv_le (csr_min_priv addr) priv))%bool;
    try discriminate Hwrite.
  destruct (bv_unsigned addr) as [|p|p]; cbn beta iota zeta in Hwrite;
    unfold mstatus_sd_synced in *; solve_sd_csr_write Hwrite Hsync.
Qed.

Lemma apply_trap_preserves_mstatus_sd h is_irq code tval :
  mstatus_sd_synced (hart_csr (apply_trap h is_irq code tval)).
Proof.
  unfold mstatus_sd_synced, apply_trap, take_trap.
  cbn beta zeta. destruct (_ && _); apply mstatus_sync_sd_idempotent.
Qed.

Local Lemma dirty_fs_preserves_mstatus_sd cs : mstatus_sd_synced (dirty_fs cs).
Proof. unfold mstatus_sd_synced, dirty_fs. cbn [csr_mstatus]. apply mstatus_sync_sd_idempotent. Qed.

Local Lemma write_xreg_preserves_csr h r value :
  hart_csr (write_xreg h r value) = hart_csr h.
Proof. unfold write_xreg. destruct (bool_decide (bv_unsigned r = 0)); reflexivity. Qed.

Local Lemma counter_update_preserves_mstatus_sd retired cs :
  mstatus_sd_synced (bump_counters retired cs) <-> mstatus_sd_synced cs.
Proof. reflexivity. Qed.

Local Lemma explicit_counter_update_preserves_mstatus_sd cycle retired cs :
  mstatus_sd_synced (bump_counters_with cycle retired cs) <-> mstatus_sd_synced cs.
Proof. reflexivity. Qed.

Local Lemma accrue_fflags_preserves_mstatus_sd cs flags :
  mstatus_sd_synced cs -> mstatus_sd_synced (accrue_fflags cs flags).
Proof.
  unfold accrue_fflags. destruct (bool_decide _); intro Hsync;
    [exact (dirty_fs_preserves_mstatus_sd _)|exact Hsync].
Qed.

Local Lemma csr_latch_preserves_mstatus_sd addr mtime before after :
  mstatus_sd_synced (csr_latch_stip_on_stce_disable addr mtime before after) <->
  mstatus_sd_synced after.
Proof. unfold csr_latch_stip_on_stce_disable. destruct (_ && _); reflexivity. Qed.

Theorem hart_step_using_preserves_mstatus_sd `{FloatOps}
    translate E (emit : HartOutcome -> HartEvent -> E) cfg irqs mtime h ev h' :
  hart_step_using translate E emit cfg irqs mtime h ev h' ->
  hart_mstatus_sd_synced h -> hart_mstatus_sd_synced h'.
Proof.
  intro Hstep. unfold hart_mstatus_sd_synced.
  destruct Hstep; intro Hsync; try exact Hsync.
  all: try match goal with
    | |- mstatus_sd_synced (hart_csr (apply_trap _ _ _ _)) =>
        exact (apply_trap_preserves_mstatus_sd _ _ _ _)
    | |- mstatus_sd_synced (hart_csr (step_waiting_wfi _ _ _)) =>
        unfold step_waiting_wfi; destruct (bool_decide _), (irq_exit_wfi irqs),
          (wfi_tw_fault h); try exact Hsync;
          exact (apply_trap_preserves_mstatus_sd _ _ _ _)
    end.
  all: try solve [unfold enter_wfi; destruct (cfg_wfi_is_nop cfg); exact Hsync].
  all: try solve [progress unfold exec_mret, exec_sret; cbn beta zeta;
    unfold mstatus_sd_synced; cbn [hart_csr csr_mstatus]; apply mstatus_sync_sd_idempotent].
  all: try unfold h2 in *; try unfold h1 in *.
  all: cbn [retire_to retire_csr_to set_pc set_csr set_tlb set_icache
    set_sbuf set_reservation set_wait write_freg hart_csr].
  all: repeat rewrite write_xreg_preserves_csr.
  all: cbn [set_csr hart_csr].
  all: rewrite ?counter_update_preserves_mstatus_sd, ?explicit_counter_update_preserves_mstatus_sd.
  all: try exact Hsync.
  all: try match goal with
    | |- mstatus_sd_synced (accrue_fflags _ _) =>
      apply accrue_fflags_preserves_mstatus_sd;
      first [exact Hsync | apply dirty_fs_preserves_mstatus_sd]
    | |- mstatus_sd_synced (dirty_fs _) => exact (dirty_fs_preserves_mstatus_sd _)
    end.
  all: try match goal with
  | Hwrite : (if ?do_write then csr_write _ _ _ _ = Some _ else _) |- _ =>
      try unfold after; destruct do_write; cbn beta iota zeta in *;
      rewrite ?csr_latch_preserves_mstatus_sd;
      first [eapply csr_write_preserves_mstatus_sd; [exact Hwrite | exact Hsync]
            | now rewrite Hwrite]
  end.
  all: unfold mstatus_sd_synced; cbn [csr_mstatus]; apply mstatus_sync_sd_idempotent.
Qed.

Theorem hart_step_direct_preserves_mstatus_sd `{FloatOps} cfg irqs mtime h ev h' :
  hart_step_direct cfg irqs mtime h ev h' ->
  hart_mstatus_sd_synced h -> hart_mstatus_sd_synced h'.
Proof.
  intros Hdirect Hsync.
  eapply hart_step_using_preserves_mstatus_sd; [exact Hdirect|exact Hsync].
Qed.

Definition mstatus_sd_hart_map (harts : gmap nat HartState) : Prop :=
  forall hid h, harts !! hid = Some h -> hart_mstatus_sd_synced h.

Definition sys_mstatus_sd_synced (sys : SysState) : Prop :=
  mstatus_sd_hart_map (sys_harts sys).

Local Lemma mstatus_sd_hart_map_insert harts hid h :
  mstatus_sd_hart_map harts -> hart_mstatus_sd_synced h ->
  mstatus_sd_hart_map (<[hid := h]> harts).
Proof.
  intros Hmap Hh k hk Hlookup. apply lookup_insert_Some in Hlookup.
  destruct Hlookup as [[_ ->] | [_ Hlookup]]; [exact Hh | eapply Hmap; eassumption].
Qed.

Local Lemma snoop_hart_preserves_csr bcfg master req hid h :
  hart_csr (snoop_hart_reservation bcfg master req hid h) = hart_csr h.
Proof.
  unfold snoop_hart_reservation.
  destruct (bus_req_write_range req) as [[pa n] |]; [|reflexivity].
  destruct master, req; cbn beta iota zeta;
    repeat (match goal with |- context [if ?c then _ else _] => destruct c end);
    destruct (hart_reservation h); cbn beta iota;
    try destruct (rsrv_overlaps _ _ _ _); reflexivity.
Qed.

Local Lemma snoop_all_harts_preserves_mstatus_sd bcfg master req harts :
  mstatus_sd_hart_map harts ->
  mstatus_sd_hart_map (snoop_all_harts bcfg master req harts).
Proof.
  intros Hmap hid h Hlookup.
  change (snoop_all_harts bcfg master req harts !! hid = Some h) in Hlookup.
  unfold snoop_all_harts in Hlookup. rewrite map_lookup_imap in Hlookup.
  destruct (harts !! hid) as [before|] eqn:Hbefore; cbn in Hlookup;
    try discriminate Hlookup.
  injection Hlookup as <-. unfold hart_mstatus_sd_synced in *.
  rewrite snoop_hart_preserves_csr. now apply (Hmap hid before Hbefore).
Qed.

Local Lemma bus_route_preserves_mstatus_sd board master req resp sys sys' :
  bus_route_step board master req sys resp sys' ->
  sys_mstatus_sd_synced sys -> sys_mstatus_sd_synced sys'.
Proof.
  intro Hroute. destruct Hroute; intro Hsync; try exact Hsync.
  destruct resp; try exact Hsync.
  unfold sys_mstatus_sd_synced in *. cbn [sys_harts] in *.
  eapply snoop_all_harts_preserves_mstatus_sd; exact Hsync.
Qed.

Local Lemma bus_txns_preserve_mstatus_sd board master txns sys sys' :
  bus_txns_step (bus_route_step board master) txns sys sys' ->
  sys_mstatus_sd_synced sys -> sys_mstatus_sd_synced sys'.
Proof.
  induction 1; intro Hsync; [exact Hsync|].
  apply IHbus_txns_step. eapply bus_route_preserves_mstatus_sd; eassumption.
Qed.

Local Lemma board_hart_step_preserves_mstatus_sd `{FloatOps} board hid sys h ev h' :
  board_hart_step board hid sys h ev h' ->
  hart_mstatus_sd_synced h -> hart_mstatus_sd_synced h'.
Proof.
  intro Hstep. unfold board_hart_step in Hstep.
  destruct (vb_sail_profile board); intro Hsync.
  - eapply hart_step_direct_preserves_mstatus_sd; eassumption.
  - eapply hart_step_using_preserves_mstatus_sd; eassumption.
Qed.

Theorem sys_step_preserves_mstatus_sd `{FloatOps} board sys ev sys' :
  sys_step board sys ev sys' -> sys_mstatus_sd_synced sys -> sys_mstatus_sd_synced sys'.
Proof.
  intro Hstep. destruct Hstep as
    [sys hid h h' Hlookup Hhart
    |sys hid h h' txns sys1 Hlookup Hhart Hbus
    |sys req resp blk' sys1 Hprofile Hdma Hbus
    |sys b uart' Hprofile Htx
    |sys b uart' Hprofile Hrx
    |sys]; intro Hsync.
  - apply mstatus_sd_hart_map_insert; [exact Hsync|].
    eapply board_hart_step_preserves_mstatus_sd; [exact Hhart|].
    now apply (Hsync hid h Hlookup).
  - apply mstatus_sd_hart_map_insert.
    + eapply bus_txns_preserve_mstatus_sd; eassumption.
    + eapply board_hart_step_preserves_mstatus_sd; [exact Hhart|].
      now apply (Hsync hid h Hlookup).
  - change (sys_mstatus_sd_synced sys1). eapply bus_route_preserves_mstatus_sd; eassumption.
  - exact Hsync.
  - exact Hsync.
  - exact Hsync.
Qed.

Lemma reset_hart_mstatus_sd_synced pc dtb hid :
  hart_mstatus_sd_synced (init_hart_state pc dtb hid).
Proof. unfold hart_mstatus_sd_synced, mstatus_sd_synced. vm_compute. auto. Qed.

Lemma reset_system_mstatus_sd_synced board pc dtb ram disk sectors :
  sys_mstatus_sd_synced (init_sys_state board pc dtb ram disk sectors).
Proof.
  change (mstatus_sd_hart_map
    (init_harts_map (vb_num_harts board) pc (Z_to_bv 64 (vb_dtb_addr board)))).
  generalize (vb_num_harts board) as n. intro n. induction n as [|n IH].
  - intros hid h Hlookup. change ((∅ : gmap nat HartState) !! hid = Some h) in Hlookup.
    rewrite lookup_empty in Hlookup. discriminate.
  - cbn [init_harts_map]. apply mstatus_sd_hart_map_insert.
    + exact IH.
    + apply reset_hart_mstatus_sd_synced.
Qed.

Theorem reachable_system_mstatus_sd_synced `{FloatOps} board
    pc dtb ram disk sectors sys :
  clos_refl_trans SysState (fun before after => exists ev, sys_step board before ev after)
    (init_sys_state board pc dtb ram disk sectors) sys -> sys_mstatus_sd_synced sys.
Proof.
  intro Hsteps. pose proof (reset_system_mstatus_sd_synced board pc dtb ram disk sectors) as Hinit.
  revert Hinit. induction Hsteps as
    [before after [ev Hstep] | before | before middle after _ IH1 _ IH2]; intro Hsync.
  - eapply sys_step_preserves_mstatus_sd; eassumption.
  - exact Hsync.
  - apply IH2. now apply IH1.
Qed.
