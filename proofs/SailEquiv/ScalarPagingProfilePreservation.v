(** * RV64 supervisor support at reachable source paging boundaries *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import base decidable gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SeqMacro MisaPreservation
  IrqEquivSelect TrapEquivProjection PrivEquiv_MretSret
  ScalarMstatusModePreservation HartStateEquiv MachineRegisterEquiv
  ScalarAccessPaging SatpModePreservation.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_paging_csrs (cs : CsrState) : Prop :=
  csr_misa cs = rva20s64_misa /\ bv_extract 34 2 (csr_mstatus cs) = Z_to_bv 2 2.

Local Lemma scalar_sxl_bits (a b : word64) :
  bv_bit a 34 = bv_bit b 34 ->
  bv_bit a 35 = bv_bit b 35 ->
  bv_extract 34 2 a = bv_extract 34 2 b.
Proof.
  unfold bv_bit. intros H34 H35.
  apply bv_eq, Z.bits_inj_iff'; intros i Hi.
  rewrite !bv_extract_unsigned.
  unfold bv_wrap, bv_modulus. change (Z.of_N 2) with 2.
  rewrite !Z.testbit_mod_pow2 by lia.
  destruct (Z.ltb_spec i 2) as [Hlow | Hhigh]; [|reflexivity].
  rewrite !Z.shiftr_spec by lia.
  assert (i = 0 \/ i = 1) by lia.
  now destruct H as [-> | ->].
Qed.

Local Lemma scalar_sxl_set_bit (ms : word64) i value :
  (i < 64)%N -> i <> 34%N -> i <> 35%N ->
  bv_extract 34 2 (bv_set_bit ms i value) = bv_extract 34 2 ms.
Proof.
  intros Hi H34 H35. apply scalar_sxl_bits.
  - rewrite bv_bit_bv_set_bit by lia. now rewrite (proj2 (N.eqb_neq _ _) H34).
  - rewrite bv_bit_bv_set_bit by lia. now rewrite (proj2 (N.eqb_neq _ _) H35).
Qed.

Local Lemma scalar_sxl_set_mpp (ms : word64) (code : bv 2) :
  bv_extract 34 2 (bv_set_field ms mstatus_MPP_lo code) = bv_extract 34 2 ms.
Proof.
  rewrite <- update_slice_eq_bv_set_field, extract_update_slice_other
    by (unfold mstatus_MPP_lo; lia).
  reflexivity.
Qed.

Local Lemma scalar_sxl_sync_sd ms :
  bv_extract 34 2 (mstatus_sync_sd ms) = bv_extract 34 2 ms.
Proof.
  unfold mstatus_sync_sd. apply scalar_sxl_set_bit; unfold mstatus_SD_bit; lia.
Qed.

Local Lemma scalar_sxl_legalize_mstatus old new :
  bv_extract 34 2 (legalize_mstatus old new) = Z_to_bv 2 2.
Proof.
  unfold legalize_mstatus. rewrite scalar_sxl_sync_sd.
  change (Z_to_bv 2 2) with (bv_extract 34 2 mstatus_hardwired_uxl_sxl).
  lazymatch goal with
  | |- bv_extract _ _ (bv_or (bv_and ?fixed _) _) = _ => set (fixed_mpp := fixed)
  end.
  apply scalar_sxl_bits;
    rewrite bv_bit_or_64, bv_bit_and_64, bv_bit_not_64 by lia.
  - change ((bv_bit fixed_mpp 34 && false || false)%bool = false).
    now rewrite andb_false_r.
  - change ((bv_bit fixed_mpp 35 && false || true)%bool = true).
    now rewrite andb_false_r.
Qed.

Local Lemma scalar_sxl_sstatus old new :
  bv_extract 34 2 (mstatus_sync_sd (bv_masked_write old new sstatus_write_mask)) =
  bv_extract 34 2 old.
Proof.
  rewrite scalar_sxl_sync_sd. apply scalar_sxl_bits;
    rewrite ScalarMstatusModePreservation.scalar_mstatus_masked_bit by lia;
    reflexivity.
Qed.

Local Lemma scalar_paging_csrs_dirty_fs cs :
  scalar_paging_csrs cs -> scalar_paging_csrs (dirty_fs cs).
Proof.
  intros [Hmisa Hsxl]. split; [exact Hmisa |].
  cbn [dirty_fs csr_mstatus]. rewrite scalar_sxl_sync_sd.
  now rewrite <- update_slice_eq_bv_set_field, extract_update_slice_other by lia.
Qed.

Local Lemma scalar_paging_csrs_accrue_fflags cs flags :
  scalar_paging_csrs cs -> scalar_paging_csrs (accrue_fflags cs flags).
Proof.
  unfold accrue_fflags. cbn beta zeta. intro Hprofile.
  destruct (bool_decide _); [now apply scalar_paging_csrs_dirty_fs | exact Hprofile].
Qed.

Local Lemma scalar_paging_csrs_latch addr mtime before after :
  scalar_paging_csrs (csr_latch_stip_on_stce_disable addr mtime before after) <->
  scalar_paging_csrs after.
Proof.
  unfold csr_latch_stip_on_stce_disable.
  destruct (_ && _); reflexivity.
Qed.

Local Ltac solve_scalar_paging_csr_write Hwrite Hprofile :=
  lazymatch type of Hwrite with
  | Some _ = Some _ =>
      injection Hwrite as <-;
      lazymatch goal with
      | |- scalar_paging_csrs (dirty_fs _) => apply scalar_paging_csrs_dirty_fs; exact Hprofile
      | _ =>
          destruct Hprofile as [Hmisa Hsxl]; split; [exact Hmisa |];
          cbn [csr_mstatus];
          lazymatch goal with
          | |- bv_extract 34 2 (legalize_mstatus _ _) = _ => apply scalar_sxl_legalize_mstatus
          | |- bv_extract 34 2 (mstatus_sync_sd (bv_masked_write _ _ _)) = _ =>
              now rewrite scalar_sxl_sstatus
          | _ => exact Hsxl
          end
      end
  | None = Some _ => discriminate Hwrite
  | (if ?cond then _ else _) = Some _ =>
      destruct cond; cbn beta iota zeta in Hwrite; solve_scalar_paging_csr_write Hwrite Hprofile
  | _ =>
      match goal with p : positive |- _ =>
        destruct p; cbn beta iota zeta in Hwrite; solve_scalar_paging_csr_write Hwrite Hprofile
      end
  end.

Lemma csr_write_preserves_scalar_paging_csrs cs priv addr v cs' :
  csr_write cs priv addr v = Some cs' ->
  scalar_paging_csrs cs ->
  scalar_paging_csrs cs'.
Proof.
  intros Hwrite Hprofile. unfold csr_write in Hwrite.
  destruct (csr_is_readonly addr || negb (priv_le (csr_min_priv addr) priv))%bool;
    try discriminate Hwrite.
  destruct (bv_unsigned addr) as [|p|p]; cbn beta iota zeta in Hwrite;
    solve_scalar_paging_csr_write Hwrite Hprofile.
Qed.

Local Lemma scalar_paging_csrs_bump inc_cy inc_ir cs :
  scalar_paging_csrs (bump_counters_with inc_cy inc_ir cs) <-> scalar_paging_csrs cs.
Proof. reflexivity. Qed.

Definition hart_scalar_paging_profile (h : HartState) : Prop :=
  scalar_paging_csrs (hart_csr h).

Local Ltac scalar_sxl_status_updates Hprofile :=
  destruct Hprofile as [Hmisa Hsxl]; split; [exact Hmisa |];
  cbn [bump_counters bump_counters_with set_counters csr_mstatus];
  repeat (first [rewrite scalar_sxl_sync_sd
                | rewrite scalar_sxl_set_mpp
                | rewrite scalar_sxl_set_bit by (cbv; congruence)]);
  exact Hsxl.

Local Lemma apply_trap_preserves_scalar_paging_profile h is_irq code tval :
  hart_scalar_paging_profile h ->
  hart_scalar_paging_profile (apply_trap h is_irq code tval).
Proof.
  unfold hart_scalar_paging_profile, apply_trap, take_trap. cbn beta zeta.
  intro Hprofile. destruct (_ && _); cbn [hart_csr]; scalar_sxl_status_updates Hprofile.
Qed.

Local Lemma step_waiting_wfi_preserves_scalar_paging_profile irqs mtime h :
  hart_scalar_paging_profile h ->
  hart_scalar_paging_profile (step_waiting_wfi irqs mtime h).
Proof.
  unfold step_waiting_wfi. intro Hprofile.
  destruct (bool_decide _), (irq_exit_wfi irqs), (wfi_tw_fault h);
    try exact Hprofile; now apply apply_trap_preserves_scalar_paging_profile.
Qed.

Theorem hart_step_using_preserves_scalar_paging_profile `{FloatOps}
    translate E (emit : HartOutcome -> HartEvent -> E) cfg irqs mtime h ev h' :
  hart_step_using translate E emit cfg irqs mtime h ev h' ->
  hart_scalar_paging_profile h ->
  hart_scalar_paging_profile h'.
Proof.
  intro Hstep. destruct Hstep; intro Hprofile; try exact Hprofile;
    try solve [now apply apply_trap_preserves_scalar_paging_profile];
    try solve [now apply step_waiting_wfi_preserves_scalar_paging_profile].
  all: unfold hart_scalar_paging_profile in *.
  all: try solve [unfold enter_wfi; destruct (cfg_wfi_is_nop cfg); exact Hprofile].
  all: try solve [unfold exec_mret; cbn beta zeta;
    destruct (negb (bool_decide (_ = PrivM)));
    cbn [bump_counters bump_counters_with set_counters hart_csr];
    scalar_sxl_status_updates Hprofile].
  all: try solve [unfold exec_sret; cbn beta zeta;
    cbn [bump_counters bump_counters_with set_counters hart_csr];
    scalar_sxl_status_updates Hprofile].
  all: try unfold h2 in *; try unfold h1 in *.
  all: cbn [retire_to retire_csr_to set_pc set_csr set_tlb set_icache
    set_sbuf set_reservation set_wait write_freg bump_counters hart_csr];
    repeat rewrite MisaPreservation.write_xreg_preserves_csr;
    cbn [set_csr hart_csr];
    rewrite ?scalar_paging_csrs_bump;
    try solve [repeat (first [apply scalar_paging_csrs_accrue_fflags
                           | apply scalar_paging_csrs_dirty_fs]); exact Hprofile].
  all: match goal with
  | Hwrite : (if ?do_write then csr_write _ _ _ _ = Some _ else _) |- _ =>
      try unfold after; destruct do_write; cbn beta iota zeta in *;
      rewrite ?scalar_paging_csrs_bump, ?scalar_paging_csrs_latch;
      first [eapply csr_write_preserves_scalar_paging_csrs; eassumption
            | now rewrite Hwrite]
  end.
Qed.

Theorem hart_macro_preserves_scalar_paging_profile `{FloatOps} {B : Type}
    cfg irqs mtime (bus : BusSlaveRel B) translate h b txns h' b' :
  hart_seq_macro_step_using cfg irqs mtime bus translate h b txns h' b' ->
  hart_scalar_paging_profile h ->
  hart_scalar_paging_profile h'.
Proof.
  destruct 1 as [h b ev h1 b1 b2 Hempty Haction Hbus Hdrain].
  change (hart_scalar_paging_profile h -> hart_scalar_paging_profile h1).
  apply (hart_step_using_preserves_scalar_paging_profile translate HartEvent (fun _ event => event)
    cfg irqs mtime h ev h1).
  now apply hart_boundary_action_using_sound.
Qed.

Local Definition scalar_paging_hart_map (harts : gmap nat HartState) : Prop :=
  forall hid h, harts !! hid = Some h -> hart_scalar_paging_profile h.

Definition sys_scalar_paging_profile (sys : SysState) : Prop :=
  scalar_paging_hart_map (sys_harts sys).

Local Lemma scalar_paging_hart_map_insert harts hid h :
  scalar_paging_hart_map harts ->
  hart_scalar_paging_profile h ->
  scalar_paging_hart_map (<[hid := h]> harts).
Proof.
  intros Hmap Hh k hk Hlookup. apply lookup_insert_Some in Hlookup.
  destruct Hlookup as [[_ ->] | [_ Hlookup]]; [exact Hh | eapply Hmap; eassumption].
Qed.

Local Lemma snoop_hart_preserves_csr bcfg master req hid h :
  hart_csr (snoop_hart_reservation bcfg master req hid h) =
  hart_csr h.
Proof.
  unfold snoop_hart_reservation.
  destruct (bus_req_write_range req) as [[pa n] |]; [|reflexivity].
  destruct master, req; cbn beta iota zeta;
    repeat (match goal with |- context [if ?c then _ else _] => destruct c end);
    destruct (hart_reservation h); cbn beta iota;
    try destruct (rsrv_overlaps _ _ _ _); reflexivity.
Qed.

Local Lemma bus_route_preserves_scalar_paging_profile board master req resp sys sys' :
  bus_route_step board master req sys resp sys' ->
  sys_scalar_paging_profile sys ->
  sys_scalar_paging_profile sys'.
Proof.
  intro Hroute. destruct Hroute; intro Hlegal; try exact Hlegal.
  destruct resp; try exact Hlegal.
  intros hid h Hlookup.
  change (snoop_all_harts board master req (sys_harts sys) !! hid = Some h) in Hlookup.
  unfold snoop_all_harts in Hlookup. rewrite map_lookup_imap in Hlookup.
  destruct (sys_harts sys !! hid) as [before|] eqn:Hbefore; cbn in Hlookup;
    try discriminate Hlookup.
  injection Hlookup as <-.
  unfold hart_scalar_paging_profile. rewrite snoop_hart_preserves_csr.
  now apply (Hlegal hid before Hbefore).
Qed.

Local Lemma bus_txns_preserve_scalar_paging_profile board master txns sys sys' :
  bus_txns_step (bus_route_step board master) txns sys sys' ->
  sys_scalar_paging_profile sys ->
  sys_scalar_paging_profile sys'.
Proof.
  induction 1; intro Hlegal; [exact Hlegal|].
  apply IHbus_txns_step. eapply bus_route_preserves_scalar_paging_profile; eassumption.
Qed.

Local Lemma board_hart_step_preserves_scalar_paging_profile `{FloatOps}
    board hid sys h ev h' :
  board_hart_step board hid sys h ev h' ->
  hart_scalar_paging_profile h ->
  hart_scalar_paging_profile h'.
Proof.
  unfold board_hart_step. destruct (vb_sail_profile board); intro Hstep;
    eapply hart_step_using_preserves_scalar_paging_profile; exact Hstep.
Qed.

Theorem sys_step_preserves_scalar_paging_profile `{FloatOps} board sys ev sys' :
  sys_step board sys ev sys' ->
  sys_scalar_paging_profile sys ->
  sys_scalar_paging_profile sys'.
Proof.
  intro Hstep.
  destruct Hstep as
    [sys hid h h' Hlookup Hhart
    |sys hid h h' txns sys1 Hlookup Hhart Hbus
    |sys req resp blk' sys1 Hprofile Hdma Hbus
    |sys b uart' Hprofile Htx
    |sys b uart' Hprofile Hrx
    |sys]; intro Hlegal.
  - apply scalar_paging_hart_map_insert; [exact Hlegal |].
    eapply board_hart_step_preserves_scalar_paging_profile;
      [exact Hhart | now apply (Hlegal hid h Hlookup)].
  - apply scalar_paging_hart_map_insert.
    + eapply bus_txns_preserve_scalar_paging_profile; eassumption.
    + eapply board_hart_step_preserves_scalar_paging_profile;
        [exact Hhart | now apply (Hlegal hid h Hlookup)].
  - change (sys_scalar_paging_profile sys1).
    eapply bus_route_preserves_scalar_paging_profile; eassumption.
  - exact Hlegal.
  - exact Hlegal.
  - exact Hlegal.
Qed.

Lemma reset_hart_scalar_paging_profile pc dtb hid :
  hart_scalar_paging_profile (init_hart_state pc dtb hid).
Proof. split; [reflexivity | apply bv_eq; vm_compute; reflexivity]. Qed.

Lemma reset_system_scalar_paging_profile board pc dtb ram disk sectors :
  sys_scalar_paging_profile (init_sys_state board pc dtb ram disk sectors).
Proof.
  change (scalar_paging_hart_map
    (init_harts_map (vb_num_harts board) pc (Z_to_bv 64 (vb_dtb_addr board)))).
  generalize (vb_num_harts board) as n. intro n.
  induction n as [|n IH].
  - intros hid h Hlookup.
    change ((∅ : gmap nat HartState) !! hid = Some h) in Hlookup.
    rewrite lookup_empty in Hlookup. discriminate.
  - cbn [init_harts_map]. apply scalar_paging_hart_map_insert.
    + exact IH.
    + apply reset_hart_scalar_paging_profile.
Qed.

Theorem reachable_system_scalar_paging_profile `{FloatOps} board
    pc dtb ram disk sectors sys :
  clos_refl_trans SysState (fun before after => exists ev, sys_step board before ev after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  sys_scalar_paging_profile sys.
Proof.
  intro Hsteps.
  assert (Hinitial := reset_system_scalar_paging_profile board pc dtb ram disk sectors).
  revert Hinitial.
  induction Hsteps as [before after [ev Hstep] | before | before middle after _ IH1 _ IH2];
    intro Hlegal.
  - eapply sys_step_preserves_scalar_paging_profile; eassumption.
  - exact Hlegal.
  - now apply IH2, IH1.
Qed.


Theorem scalar_paging_registers_from_hart h s eff :
  R_hart h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_paging_registers (hart_csr h) eff s.
Proof.
  intros Hhart [Hmisa Hsxl] Hsatp _.
  pose proof (R_hart_machine_csrs h s Hhart) as Hmachine.
  pose proof (R_hart_supervisor_csrs h s Hhart) as Hsupervisor.
  split; [exact (R_sc_satp _ _ Hsupervisor) |].
  split.
  - pose proof (R_mc_misa _ _ Hmachine) as Hrelated.
    unfold SailPostlude.sail_misa_reg in Hrelated.
    rewrite Hrelated, Hmisa. vm_compute. reflexivity.
  - split; [|exact Hsatp].
    rewrite (R_mc_mstatus _ _ Hmachine).
    unfold Sail._get_Mstatus_SXL, subrange_vec_dec.
    rewrite !autocast_refl. unfold to_word_idx. rewrite !MachineWord.cast_idx_refl.
    exact Hsxl.
Qed.

Theorem scalar_paging_registers_from_reachable `{FloatOps} board
    pc dtb ram disk sectors sys hid h s eff :
  clos_refl_trans SysState (fun before after => exists ev, sys_step board before ev after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  sys_harts sys !! hid = Some h ->
  R_hart h s ->
  scalar_paging_registers (hart_csr h) eff s.
Proof.
  intros Hsteps Hlookup Hhart. apply scalar_paging_registers_from_hart; [exact Hhart | |].
  - exact (reachable_system_scalar_paging_profile board pc dtb ram disk sectors sys
      Hsteps hid h Hlookup).
  - exact (reachable_system_satp_mode_legal board pc dtb ram disk sectors sys
      Hsteps hid h Hlookup).
Qed.
