(** * MPV and MPP invariants at reachable scalar instruction boundaries *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import base decidable gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SeqMacro MisaPreservation
  IrqEquivSelect TrapEquivProjection PrivEquiv_MretSret.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_mstatus_mode_legal (ms : word64) : Prop :=
  bv_bit ms 39 = false /\ bv_unsigned (bv_extract 11 2 ms) <> 2.

Local Lemma scalar_mstatus_mpp_bits (a b : word64) :
  bv_bit a 11 = bv_bit b 11 ->
  bv_bit a 12 = bv_bit b 12 ->
  bv_extract 11 2 a = bv_extract 11 2 b.
Proof.
  unfold bv_bit. intros H11 H12.
  apply bv_eq, Z.bits_inj_iff'; intros i Hi.
  rewrite !bv_extract_unsigned.
  unfold bv_wrap, bv_modulus. change (Z.of_N 2) with 2.
  rewrite !Z.testbit_mod_pow2 by lia.
  destruct (Z.ltb_spec i 2) as [Hlow | Hhigh]; [|reflexivity].
  rewrite !Z.shiftr_spec by lia.
  assert (i = 0 \/ i = 1) by lia.
  now destruct H as [-> | ->].
Qed.

Local Lemma scalar_mstatus_set_bit_other ms i value :
  i <> 11%N -> i <> 12%N -> i <> 39%N -> (i < 64)%N ->
  scalar_mstatus_mode_legal ms ->
  scalar_mstatus_mode_legal (bv_set_bit ms i value).
Proof.
  intros H11 H12 H39 Hi [Hmpv Hmpp]. split.
  - rewrite bv_bit_bv_set_bit by lia.
    now rewrite (proj2 (N.eqb_neq _ _) H39).
  - erewrite scalar_mstatus_mpp_bits with (b := ms); [exact Hmpp | |].
    + rewrite bv_bit_bv_set_bit by lia. now rewrite (proj2 (N.eqb_neq _ _) H11).
    + rewrite bv_bit_bv_set_bit by lia. now rewrite (proj2 (N.eqb_neq _ _) H12).
Qed.

Local Lemma scalar_mstatus_sync_sd ms :
  scalar_mstatus_mode_legal ms ->
  scalar_mstatus_mode_legal (mstatus_sync_sd ms).
Proof.
  unfold mstatus_sync_sd. apply scalar_mstatus_set_bit_other; try (unfold mstatus_SD_bit; lia).
Qed.

Local Lemma scalar_mstatus_set_mpp ms (code : bv 2) :
  bv_unsigned code <> 2 ->
  bv_bit ms 39 = false ->
  scalar_mstatus_mode_legal (bv_set_field ms 11 code).
Proof.
  intros Hcode Hmpv. split.
  - rewrite bv_bit_bv_set_field by lia. exact Hmpv.
  - rewrite <- update_slice_eq_bv_set_field, extract_update_slice_same by lia.
    exact Hcode.
Qed.

Local Lemma scalar_mstatus_set_mpp_priv ms priv :
  scalar_mstatus_mode_legal ms ->
  scalar_mstatus_mode_legal (bv_set_field ms mstatus_MPP_lo (priv_to_bv priv)).
Proof.
  intros [Hmpv _]. apply scalar_mstatus_set_mpp; [|exact Hmpv].
  destruct priv; vm_compute; discriminate.
Qed.

Local Lemma scalar_mstatus_masked_bit (old new mask : word64) i :
  (i < 64)%N ->
  bv_bit (bv_masked_write old new mask) i =
    if bv_bit mask i then bv_bit new i else bv_bit old i.
Proof.
  intro Hi.
  unfold bv_masked_write.
  rewrite bv_bit_or_64, !bv_bit_and_64, bv_bit_not_64 by exact Hi.
  destruct (bv_bit mask i); now rewrite ?andb_true_r, ?andb_false_r, ?orb_false_l, ?orb_false_r.
Qed.

Local Lemma scalar_mstatus_sstatus old new :
  scalar_mstatus_mode_legal old ->
  scalar_mstatus_mode_legal (mstatus_sync_sd (bv_masked_write old new sstatus_write_mask)).
Proof.
  intros [Hmpv Hmpp]. apply scalar_mstatus_sync_sd. split.
  - rewrite scalar_mstatus_masked_bit by lia. exact Hmpv.
  - erewrite scalar_mstatus_mpp_bits with (b := old); [exact Hmpp | |].
    all: rewrite scalar_mstatus_masked_bit by lia; reflexivity.
Qed.

Local Lemma scalar_mstatus_hardwire_xl ms :
  scalar_mstatus_mode_legal ms ->
  scalar_mstatus_mode_legal (bv_or
    (bv_and ms (bv_not (Z_to_bv 64 0x0000000F00000000))) mstatus_hardwired_uxl_sxl).
Proof.
  intros [Hmpv Hmpp]. split.
  - rewrite bv_bit_or_64, bv_bit_and_64, bv_bit_not_64 by lia.
    change ((bv_bit ms 39 && negb false || false)%bool = false).
    now rewrite andb_true_r, orb_false_r.
  - erewrite scalar_mstatus_mpp_bits with (b := ms); [exact Hmpp | |].
    all: rewrite bv_bit_or_64, bv_bit_and_64, bv_bit_not_64 by lia.
    + change ((bv_bit ms 11 && negb false || false)%bool = bv_bit ms 11).
      now rewrite andb_true_r, orb_false_r.
    + change ((bv_bit ms 12 && negb false || false)%bool = bv_bit ms 12).
      now rewrite andb_true_r, orb_false_r.
Qed.

Lemma scalar_legalize_mstatus_preserves_mode old new :
  scalar_mstatus_mode_legal old ->
  scalar_mstatus_mode_legal (legalize_mstatus old new).
Proof.
  intros [Hmpv _]. unfold legalize_mstatus.
  apply scalar_mstatus_sync_sd, scalar_mstatus_hardwire_xl.
  set (merged := bv_masked_write old new mstatus_writable_mask).
  assert (Hmerged : bv_bit merged 39 = false).
  { unfold merged. rewrite scalar_mstatus_masked_bit by lia. exact Hmpv. }
  destruct (bool_decide (bv_unsigned (bv_extract 11 2 merged) = 2)) eqn:Hreserved.
  - apply scalar_mstatus_set_mpp; [vm_compute; discriminate | exact Hmerged].
  - split; [exact Hmerged | now apply bool_decide_eq_false_1 in Hreserved].
Qed.

Local Lemma scalar_mstatus_dirty_fs cs :
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_mstatus_mode_legal (csr_mstatus (dirty_fs cs)).
Proof.
  cbn [dirty_fs csr_mstatus]. intro Hlegal. apply scalar_mstatus_sync_sd.
  destruct Hlegal as [Hmpv Hmpp]. split.
  - rewrite bv_bit_bv_set_field by lia. exact Hmpv.
  - rewrite <- update_slice_eq_bv_set_field, extract_update_slice_other by lia.
    exact Hmpp.
Qed.

Definition hart_scalar_mstatus_mode_legal (h : HartState) : Prop :=
  scalar_mstatus_mode_legal (csr_mstatus (hart_csr h)).

Local Ltac solve_scalar_mstatus_write Hwrite Hlegal :=
  lazymatch type of Hwrite with
  | Some _ = Some _ =>
      injection Hwrite as <-; cbn [csr_mstatus];
      lazymatch goal with
      | |- scalar_mstatus_mode_legal (legalize_mstatus _ _) =>
          apply scalar_legalize_mstatus_preserves_mode; exact Hlegal
      | |- scalar_mstatus_mode_legal (mstatus_sync_sd (bv_masked_write _ _ _)) =>
          apply scalar_mstatus_sstatus; exact Hlegal
      | |- scalar_mstatus_mode_legal (csr_mstatus (dirty_fs _)) =>
          apply scalar_mstatus_dirty_fs; exact Hlegal
      | _ => exact Hlegal
      end
  | None = Some _ => discriminate Hwrite
  | (if ?cond then _ else _) = Some _ =>
      destruct cond; cbn beta iota zeta in Hwrite; solve_scalar_mstatus_write Hwrite Hlegal
  | _ =>
      match goal with p : positive |- _ =>
        destruct p; cbn beta iota zeta in Hwrite; solve_scalar_mstatus_write Hwrite Hlegal
      end
  end.

Lemma csr_write_preserves_scalar_mstatus_mode cs priv addr v cs' :
  csr_write cs priv addr v = Some cs' ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_mstatus_mode_legal (csr_mstatus cs').
Proof.
  intros Hwrite Hlegal. unfold csr_write in Hwrite.
  destruct (csr_is_readonly addr || negb (priv_le (csr_min_priv addr) priv))%bool;
    try discriminate Hwrite.
  destruct (bv_unsigned addr) as [|p|p]; cbn beta iota zeta in Hwrite;
    solve_scalar_mstatus_write Hwrite Hlegal.
Qed.

Local Ltac scalar_mstatus_bit_updates Hlegal :=
  repeat (first [apply scalar_mstatus_sync_sd
    | apply scalar_mstatus_set_bit_other; [discriminate | discriminate | discriminate | reflexivity |]
    | apply scalar_mstatus_set_mpp_priv]);
  exact Hlegal.

Local Lemma apply_trap_preserves_scalar_mstatus h is_irq code tval :
  hart_scalar_mstatus_mode_legal h ->
  hart_scalar_mstatus_mode_legal (apply_trap h is_irq code tval).
Proof.
  unfold hart_scalar_mstatus_mode_legal, apply_trap, take_trap. cbn beta zeta.
  intro Hlegal. destruct (_ && _); cbn [hart_csr csr_mstatus]; scalar_mstatus_bit_updates Hlegal.
Qed.

Local Lemma step_waiting_wfi_preserves_scalar_mstatus irqs mtime h :
  hart_scalar_mstatus_mode_legal h ->
  hart_scalar_mstatus_mode_legal (step_waiting_wfi irqs mtime h).
Proof.
  unfold step_waiting_wfi. intro Hlegal.
  destruct (bool_decide _), (irq_exit_wfi irqs), (wfi_tw_fault h);
    try exact Hlegal; now apply apply_trap_preserves_scalar_mstatus.
Qed.

Local Lemma accrue_fflags_preserves_scalar_mstatus cs flags :
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_mstatus_mode_legal (csr_mstatus (accrue_fflags cs flags)).
Proof.
  unfold accrue_fflags. cbn beta zeta. intro Hlegal.
  destruct (bool_decide _); [now apply scalar_mstatus_dirty_fs | exact Hlegal].
Qed.

Local Lemma csr_latch_preserves_mstatus addr mtime before after :
  csr_mstatus (csr_latch_stip_on_stce_disable addr mtime before after) = csr_mstatus after.
Proof. unfold csr_latch_stip_on_stce_disable. destruct (_ && _); reflexivity. Qed.

Theorem hart_step_using_preserves_scalar_mstatus_mode `{FloatOps}
    translate E (emit : HartOutcome -> HartEvent -> E) cfg irqs mtime h ev h' :
  hart_step_using translate E emit cfg irqs mtime h ev h' ->
  hart_scalar_mstatus_mode_legal h ->
  hart_scalar_mstatus_mode_legal h'.
Proof.
  intro Hstep. destruct Hstep; intro Hlegal; try exact Hlegal;
    try solve [now apply apply_trap_preserves_scalar_mstatus];
    try solve [now apply step_waiting_wfi_preserves_scalar_mstatus].
  all: unfold hart_scalar_mstatus_mode_legal in *.
  all: try solve [unfold enter_wfi; destruct (cfg_wfi_is_nop cfg); exact Hlegal].
  all: try solve [unfold exec_mret; cbn beta zeta;
    destruct (negb (bool_decide (_ = PrivM)));
    cbn [bump_counters bump_counters_with set_counters hart_csr csr_mstatus];
    scalar_mstatus_bit_updates Hlegal].
  all: try solve [unfold exec_sret; cbn beta zeta;
    cbn [bump_counters bump_counters_with set_counters hart_csr csr_mstatus];
    scalar_mstatus_bit_updates Hlegal].
  all: try unfold h2 in *; try unfold h1 in *.
  all: cbn [retire_to retire_csr_to set_pc set_csr set_tlb set_icache
    set_sbuf set_reservation set_wait write_freg bump_counters bump_counters_with
    set_counters hart_csr csr_mstatus];
    repeat rewrite MisaPreservation.write_xreg_preserves_csr;
    cbn [set_csr hart_csr csr_mstatus];
    try solve [repeat (first [apply accrue_fflags_preserves_scalar_mstatus
                           | apply scalar_mstatus_dirty_fs]); exact Hlegal].
  all: match goal with
  | Hwrite : (if ?do_write then csr_write _ _ _ _ = Some _ else _) |- _ =>
      try unfold after; destruct do_write; cbn beta iota zeta in *;
      rewrite ?csr_latch_preserves_mstatus;
      first [eapply csr_write_preserves_scalar_mstatus_mode; eassumption
            | now rewrite Hwrite]
  end.
Qed.

Theorem hart_macro_preserves_scalar_mstatus_mode `{FloatOps} {B : Type}
    cfg irqs mtime (bus : BusSlaveRel B) translate h b txns h' b' :
  hart_seq_macro_step_using cfg irqs mtime bus translate h b txns h' b' ->
  hart_scalar_mstatus_mode_legal h ->
  hart_scalar_mstatus_mode_legal h'.
Proof.
  destruct 1 as [h b ev h1 b1 b2 Hempty Haction Hbus Hdrain].
  change (hart_scalar_mstatus_mode_legal h -> hart_scalar_mstatus_mode_legal h1).
  apply (hart_step_using_preserves_scalar_mstatus_mode translate HartEvent (fun _ event => event)
    cfg irqs mtime h ev h1).
  now apply hart_boundary_action_using_sound.
Qed.

Local Definition scalar_mstatus_legal_hart_map (harts : gmap nat HartState) : Prop :=
  forall hid h, harts !! hid = Some h -> hart_scalar_mstatus_mode_legal h.

Definition sys_scalar_mstatus_mode_legal (sys : SysState) : Prop :=
  scalar_mstatus_legal_hart_map (sys_harts sys).

Local Lemma scalar_mstatus_legal_hart_map_insert harts hid h :
  scalar_mstatus_legal_hart_map harts ->
  hart_scalar_mstatus_mode_legal h ->
  scalar_mstatus_legal_hart_map (<[hid := h]> harts).
Proof.
  intros Hmap Hh k hk Hlookup. apply lookup_insert_Some in Hlookup.
  destruct Hlookup as [[_ ->] | [_ Hlookup]]; [exact Hh | eapply Hmap; eassumption].
Qed.

Local Lemma snoop_hart_preserves_scalar_mstatus bcfg master req hid h :
  csr_mstatus (hart_csr (snoop_hart_reservation bcfg master req hid h)) =
  csr_mstatus (hart_csr h).
Proof.
  unfold snoop_hart_reservation.
  destruct (bus_req_write_range req) as [[pa n] |]; [|reflexivity].
  destruct master, req; cbn beta iota zeta;
    repeat (match goal with |- context [if ?c then _ else _] => destruct c end);
    destruct (hart_reservation h); cbn beta iota;
    try destruct (rsrv_overlaps _ _ _ _); reflexivity.
Qed.

Local Lemma bus_route_preserves_scalar_mstatus_mode board master req resp sys sys' :
  bus_route_step board master req sys resp sys' ->
  sys_scalar_mstatus_mode_legal sys ->
  sys_scalar_mstatus_mode_legal sys'.
Proof.
  intro Hroute. destruct Hroute; intro Hlegal; try exact Hlegal.
  destruct resp; try exact Hlegal.
  intros hid h Hlookup.
  change (snoop_all_harts board master req (sys_harts sys) !! hid = Some h) in Hlookup.
  unfold snoop_all_harts in Hlookup. rewrite map_lookup_imap in Hlookup.
  destruct (sys_harts sys !! hid) as [before|] eqn:Hbefore; cbn in Hlookup;
    try discriminate Hlookup.
  injection Hlookup as <-.
  unfold hart_scalar_mstatus_mode_legal. rewrite snoop_hart_preserves_scalar_mstatus.
  now apply (Hlegal hid before Hbefore).
Qed.

Local Lemma bus_txns_preserve_scalar_mstatus_mode board master txns sys sys' :
  bus_txns_step (bus_route_step board master) txns sys sys' ->
  sys_scalar_mstatus_mode_legal sys ->
  sys_scalar_mstatus_mode_legal sys'.
Proof.
  induction 1; intro Hlegal; [exact Hlegal|].
  apply IHbus_txns_step. eapply bus_route_preserves_scalar_mstatus_mode; eassumption.
Qed.

Local Lemma board_hart_step_preserves_scalar_mstatus_mode `{FloatOps}
    board hid sys h ev h' :
  board_hart_step board hid sys h ev h' ->
  hart_scalar_mstatus_mode_legal h ->
  hart_scalar_mstatus_mode_legal h'.
Proof.
  unfold board_hart_step. destruct (vb_sail_profile board); intro Hstep;
    eapply hart_step_using_preserves_scalar_mstatus_mode; exact Hstep.
Qed.

Theorem sys_step_preserves_scalar_mstatus_mode `{FloatOps} board sys ev sys' :
  sys_step board sys ev sys' ->
  sys_scalar_mstatus_mode_legal sys ->
  sys_scalar_mstatus_mode_legal sys'.
Proof.
  intro Hstep.
  destruct Hstep as
    [sys hid h h' Hlookup Hhart
    |sys hid h h' txns sys1 Hlookup Hhart Hbus
    |sys req resp blk' sys1 Hprofile Hdma Hbus
    |sys b uart' Hprofile Htx
    |sys b uart' Hprofile Hrx
    |sys]; intro Hlegal.
  - apply scalar_mstatus_legal_hart_map_insert; [exact Hlegal |].
    eapply board_hart_step_preserves_scalar_mstatus_mode;
      [exact Hhart | now apply (Hlegal hid h Hlookup)].
  - apply scalar_mstatus_legal_hart_map_insert.
    + eapply bus_txns_preserve_scalar_mstatus_mode; eassumption.
    + eapply board_hart_step_preserves_scalar_mstatus_mode;
        [exact Hhart | now apply (Hlegal hid h Hlookup)].
  - change (sys_scalar_mstatus_mode_legal sys1).
    eapply bus_route_preserves_scalar_mstatus_mode; eassumption.
  - exact Hlegal.
  - exact Hlegal.
  - exact Hlegal.
Qed.

Lemma reset_hart_scalar_mstatus_mode_legal pc dtb hid :
  hart_scalar_mstatus_mode_legal (init_hart_state pc dtb hid).
Proof. split; vm_compute; [reflexivity | discriminate]. Qed.

Lemma reset_system_scalar_mstatus_mode_legal board pc dtb ram disk sectors :
  sys_scalar_mstatus_mode_legal (init_sys_state board pc dtb ram disk sectors).
Proof.
  change (scalar_mstatus_legal_hart_map
    (init_harts_map (vb_num_harts board) pc (Z_to_bv 64 (vb_dtb_addr board)))).
  generalize (vb_num_harts board) as n. intro n.
  induction n as [|n IH].
  - intros hid h Hlookup.
    change ((∅ : gmap nat HartState) !! hid = Some h) in Hlookup.
    rewrite lookup_empty in Hlookup. discriminate.
  - cbn [init_harts_map]. apply scalar_mstatus_legal_hart_map_insert.
    + exact IH.
    + apply reset_hart_scalar_mstatus_mode_legal.
Qed.

Theorem reachable_system_scalar_mstatus_mode_legal `{FloatOps} board
    pc dtb ram disk sectors sys :
  clos_refl_trans SysState (fun before after => exists ev, sys_step board before ev after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  sys_scalar_mstatus_mode_legal sys.
Proof.
  intro Hsteps.
  assert (Hinitial := reset_system_scalar_mstatus_mode_legal board pc dtb ram disk sectors).
  revert Hinitial.
  induction Hsteps as [before after [ev Hstep] | before | before middle after _ IH1 _ IH2];
    intro Hlegal.
  - eapply sys_step_preserves_scalar_mstatus_mode; eassumption.
  - exact Hlegal.
  - now apply IH2, IH1.
Qed.

(** The invariant supplies the status observations used by
    [sail_scalar_effective_privilege]. *)
Theorem scalar_mstatus_mode_legal_effective_privilege ms :
  scalar_mstatus_mode_legal ms ->
  Sail._get_Mstatus_MPV ms = Z_to_bv 1 0 /\
  (bv_bit ms mstatus_MPRV_bit = true ->
    exists p, priv_of_bv (bv_extract 11 2 ms) = Some p).
Proof.
  intros [Hmpv Hmpp]. split.
  - unfold Sail._get_Mstatus_MPV, subrange_vec_dec.
    rewrite !autocast_refl. unfold to_word_idx. rewrite !MachineWord.cast_idx_refl.
    apply bv_eq.
    rewrite bv_bit_via_extract in Hmpv.
    pose proof (bv_unsigned_in_range 1 (bv_extract 39 1 ms)) as Hrange.
    change (0 <= bv_unsigned (bv_extract 39 1 ms) < 2) in Hrange.
    assert (bv_unsigned (bv_extract 39 1 ms) = 0 \/
            bv_unsigned (bv_extract 39 1 ms) = 1) by lia.
    destruct H as [Hz | Ho]; [exact Hz | now rewrite Ho in Hmpv].
  - intros _. unfold priv_of_bv.
    pose proof (bv_unsigned_in_range 2 (bv_extract 11 2 ms)) as Hrange.
    change (0 <= bv_unsigned (bv_extract 11 2 ms) < 4) in Hrange.
    assert (bv_unsigned (bv_extract 11 2 ms) = 0 \/
            bv_unsigned (bv_extract 11 2 ms) = 1 \/
            bv_unsigned (bv_extract 11 2 ms) = 3) as [-> | [-> | ->]] by lia.
    all: eexists; reflexivity.
Qed.
