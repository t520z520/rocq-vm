(** * The source board preserves the unavailable supervisor mstatus fields *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import base decidable gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MisaPreservation BoardHartInvariant PrivEquiv_MretSret IrqEquivSelect ScalarAccessSstatusView.

Open Scope Z_scope.

Definition sstatus_fixed_bit (index : N) : Prop :=
  index = 9%N \/ index = 10%N \/ index = 23%N.

Section UnavailableStatusBit.
Variable bit : N.
Hypothesis Hfixed : sstatus_fixed_bit bit.

Local Ltac solve_fixed_index :=
  let Hindex := fresh in
  pose proof Hfixed as Hindex;
  destruct Hindex as [-> | [-> | ->]];
  cbv [mstatus_MPP_lo mstatus_MPRV_bit mstatus_SIE_bit mstatus_MIE_bit
    mstatus_SPIE_bit mstatus_MPIE_bit mstatus_SPP_bit mstatus_SD_bit] in *;
  first [assumption | reflexivity | discriminate | lia].

Local Definition csr_fixed_status (cs : CsrState) : bool := bv_bit (csr_mstatus cs) bit.
Local Definition hart_fixed_status (h : HartState) : bool := csr_fixed_status (hart_csr h).

Local Lemma fixed_status_set_bit (ms : word64) i b : (i < 64)%N -> i <> bit ->
  bv_bit (bv_set_bit ms i b) bit = bv_bit ms bit.
Proof.
  intros Hi Hother. rewrite bv_bit_bv_set_bit by solve_fixed_index.
  now rewrite (proj2 (N.eqb_neq _ _) Hother).
Qed.

Local Lemma fixed_status_set_field (n : N) (ms : word64) off (value : bv n) :
  (off + n <= 64)%N ->
  ((off + n <= bit)%N \/ (bit < off)%N) ->
  bv_bit (bv_set_field ms off value) bit = bv_bit ms bit.
Proof.
  intros Hwidth Houtside. rewrite bv_bit_bv_set_field by solve_fixed_index.
  destruct Houtside as [Habove|Hbelow].
  - now rewrite (proj2 (N.ltb_ge _ _) Habove), andb_false_r.
  - now rewrite (proj2 (N.leb_gt _ _) Hbelow), andb_false_l.
Qed.

Local Lemma fixed_status_sync ms :
  bv_bit (mstatus_sync_sd ms) bit = bv_bit ms bit.
Proof. unfold mstatus_sync_sd, mstatus_SD_bit. apply fixed_status_set_bit; solve_fixed_index. Qed.

Local Lemma fixed_status_masked (old new mask : word64) :
  bv_bit mask bit = false ->
  bv_bit (bv_masked_write old new mask) bit = bv_bit old bit.
Proof.
  intro Hmask. unfold bv_masked_write.
  rewrite bv_bit_or_64, !bv_bit_and_64, bv_bit_not_64 by solve_fixed_index.
  now rewrite Hmask, andb_false_r, andb_true_r, orb_false_r.
Qed.

Local Lemma fixed_status_hardwired_xl (ms : word64) :
  bv_bit (bv_or (bv_and ms (bv_not (Z_to_bv 64 0x0000000F00000000)))
    mstatus_hardwired_uxl_sxl) bit = bv_bit ms bit.
Proof.
  rewrite bv_bit_or_64, bv_bit_and_64, bv_bit_not_64 by solve_fixed_index.
  assert (Hx : bv_bit (Z_to_bv 64 0x0000000F00000000) bit = false)
    by (destruct Hfixed as [-> | [-> | ->]]; reflexivity).
  assert (Hy : bv_bit mstatus_hardwired_uxl_sxl bit = false)
    by (destruct Hfixed as [-> | [-> | ->]]; reflexivity).
  now rewrite Hx, Hy, andb_true_r, orb_false_r.
Qed.

Local Lemma fixed_status_legalize_mstatus old new :
  bv_bit (legalize_mstatus old new) bit = bv_bit old bit.
Proof.
  unfold legalize_mstatus. rewrite fixed_status_sync, fixed_status_hardwired_xl.
  destruct (bool_decide _); rewrite ?fixed_status_set_field by solve_fixed_index;
    apply fixed_status_masked; destruct Hfixed as [-> | [-> | ->]]; reflexivity.
Qed.

Local Lemma fixed_status_sstatus old new :
  bv_bit (mstatus_sync_sd (bv_masked_write old new sstatus_write_mask)) bit =
  bv_bit old bit.
Proof. rewrite fixed_status_sync. apply fixed_status_masked.
  destruct Hfixed as [-> | [-> | ->]]; reflexivity. Qed.

Local Lemma fixed_status_dirty_fs cs : csr_fixed_status (dirty_fs cs) = csr_fixed_status cs.
Proof. unfold csr_fixed_status, dirty_fs. cbn [csr_mstatus]. rewrite fixed_status_sync. apply fixed_status_set_field; solve_fixed_index. Qed.

Local Ltac solve_fixed_status_write Hwrite :=
  lazymatch type of Hwrite with
  | Some _ = Some _ =>
      injection Hwrite as <-;
      lazymatch goal with
      | |- csr_fixed_status (dirty_fs _) = _ => rewrite fixed_status_dirty_fs; reflexivity
      | |- _ =>
          unfold csr_fixed_status; cbn [csr_mstatus];
          lazymatch goal with
          | |- bv_bit (legalize_mstatus _ _) _ = _ => apply fixed_status_legalize_mstatus
          | |- bv_bit (mstatus_sync_sd (bv_masked_write _ _ _)) _ = _ => apply fixed_status_sstatus
          | |- _ => reflexivity
          end
      end
  | None = Some _ => discriminate Hwrite
  | (if ?cond then _ else _) = Some _ =>
      destruct cond; cbn beta iota zeta in Hwrite; solve_fixed_status_write Hwrite
  | _ =>
      lazymatch goal with
      | p : positive |- _ =>
          destruct p; cbn beta iota zeta in Hwrite; solve_fixed_status_write Hwrite
      | _ => let t := type of Hwrite in fail 1 "Unsupported CSR write case:" t
      end
  end.

Local Lemma csr_write_preserves_fixed_status cs priv addr v cs' :
  csr_write cs priv addr v = Some cs' -> csr_fixed_status cs' = csr_fixed_status cs.
Proof.
  intro Hwrite. unfold csr_write in Hwrite.
  destruct (csr_is_readonly addr || negb (priv_le (csr_min_priv addr) priv))%bool;
    try discriminate Hwrite.
  destruct (bv_unsigned addr) as [|p|p]; cbn beta iota zeta in Hwrite;
    solve_fixed_status_write Hwrite.
Qed.

Local Ltac fixed_status_updates :=
  repeat first [rewrite fixed_status_sync | rewrite fixed_status_set_bit by solve_fixed_index
               | rewrite fixed_status_set_field by solve_fixed_index];
  reflexivity.

Local Lemma apply_trap_preserves_fixed_status h is_irq code tval :
  hart_fixed_status (apply_trap h is_irq code tval) = hart_fixed_status h.
Proof.
  unfold hart_fixed_status, csr_fixed_status, apply_trap, take_trap. cbn beta zeta.
  destruct (_ && _); cbn [bump_counters bump_counters_with set_counters hart_csr csr_mstatus]; fixed_status_updates.
Qed.

Local Lemma waiting_preserves_fixed_status irqs mtime h :
  hart_fixed_status (step_waiting_wfi irqs mtime h) = hart_fixed_status h.
Proof.
  unfold step_waiting_wfi.
  destruct (bool_decide _), (irq_exit_wfi irqs), (wfi_tw_fault h);
    try reflexivity; apply apply_trap_preserves_fixed_status.
Qed.

Local Lemma accrue_fflags_preserves_fixed_status cs flags :
  csr_fixed_status (accrue_fflags cs flags) = csr_fixed_status cs.
Proof.
  unfold accrue_fflags. cbn beta zeta.
  destruct (bool_decide _); [now rewrite fixed_status_dirty_fs | reflexivity].
Qed.

Local Lemma latch_preserves_fixed_status addr mtime before after :
  csr_fixed_status (csr_latch_stip_on_stce_disable addr mtime before after) = csr_fixed_status after.
Proof. unfold csr_latch_stip_on_stce_disable. destruct (_ && _); reflexivity. Qed.

Local Lemma bump_preserves_fixed_status retired cs :
  csr_fixed_status (bump_counters retired cs) = csr_fixed_status cs.
Proof. reflexivity. Qed.

Local Lemma bump_with_preserves_fixed_status cycle retired cs :
  csr_fixed_status (bump_counters_with cycle retired cs) = csr_fixed_status cs.
Proof. reflexivity. Qed.

Lemma hart_step_using_preserves_fixed_status `{FloatOps}
    translate E (emit : HartOutcome -> HartEvent -> E) cfg irqs mtime h ev h' :
  hart_step_using translate E emit cfg irqs mtime h ev h' ->
  hart_fixed_status h' = hart_fixed_status h.
Proof.
  intros Hstep. destruct Hstep; try reflexivity;
    try solve [apply apply_trap_preserves_fixed_status]; try solve [apply waiting_preserves_fixed_status].
  all: try solve [unfold enter_wfi; destruct (cfg_wfi_is_nop cfg); reflexivity].
  all: try solve [unfold hart_fixed_status, csr_fixed_status, exec_mret; cbn beta zeta;
    destruct (negb (bool_decide (_ = PrivM)));
    cbn [bump_counters bump_counters_with set_counters hart_csr csr_mstatus]; fixed_status_updates].
  all: try solve [unfold hart_fixed_status, csr_fixed_status, exec_sret; cbn beta zeta;
    cbn [bump_counters bump_counters_with set_counters hart_csr csr_mstatus]; fixed_status_updates].
  all: unfold hart_fixed_status; try unfold h2 in *; try unfold h1 in *.
  all: try solve [lazymatch goal with
    | |- csr_fixed_status (hart_csr (apply_trap ?before ?is_irq ?code ?value)) = _ =>
        change (hart_fixed_status (apply_trap before is_irq code value) = hart_fixed_status h);
        rewrite apply_trap_preserves_fixed_status; reflexivity
    end].
  all: cbn [retire_to retire_csr_to set_pc set_csr set_tlb set_icache
    set_sbuf set_reservation set_wait write_freg bump_counters bump_counters_with
    set_counters hart_csr];
    repeat rewrite MisaPreservation.write_xreg_preserves_csr;
    cbn [set_csr hart_csr]; rewrite ?bump_preserves_fixed_status, ?bump_with_preserves_fixed_status,
      ?accrue_fflags_preserves_fixed_status, ?fixed_status_dirty_fs;
    try reflexivity.
  all: try match goal with
  | Hwrite : (if ?do_write then csr_write _ _ _ _ = Some _ else _) |- _ =>
      try unfold after; destruct do_write; cbn beta iota zeta in *;
      rewrite ?latch_preserves_fixed_status;
      first [eapply csr_write_preserves_fixed_status; eassumption | now rewrite Hwrite]
  end.
Qed.

Theorem reachable_board_hart_fixed_status_clear `{FloatOps} board pc dtb ram disk sectors sys :
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  board_harts_satisfy (fun h => bv_bit (csr_mstatus (hart_csr h)) bit = false) (sys_harts sys).
Proof.
  apply reachable_board_harts_satisfy.
  - intros h rsrv HFixedStatus. exact HFixedStatus.
  - intros hid before h ev h' Hstep Hfixed_status.
    change (hart_fixed_status h' = false).
    unfold board_hart_step in Hstep.
    destruct (vb_sail_profile board);
      rewrite (hart_step_using_preserves_fixed_status _ _ _ _ _ _ _ _ _ Hstep); exact Hfixed_status.
  - intros hid. destruct Hfixed as [-> | [-> | ->]]; reflexivity.
Qed.
End UnavailableStatusBit.

Theorem reachable_board_hart_sstatus_fixed_clear `{FloatOps} board pc dtb ram disk sectors sys :
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  board_harts_satisfy (fun h => sstatus_fixed_fields_clear (csr_mstatus (hart_csr h))) (sys_harts sys).
Proof.
  intros Hreach hid h Hlookup. unfold sstatus_fixed_fields_clear.
  split.
  - eapply reachable_board_hart_fixed_status_clear; [left; reflexivity | exact Hreach | exact Hlookup].
  - split.
    + eapply reachable_board_hart_fixed_status_clear; [right; left; reflexivity | exact Hreach | exact Hlookup].
    + eapply reachable_board_hart_fixed_status_clear; [right; right; reflexivity | exact Hreach | exact Hlookup].
Qed.
