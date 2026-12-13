(** * The configured old mstatus fields needed for source/Sail write agreement *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import base decidable gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MisaPreservation BoardHartInvariant PrivEquiv_MretSret IrqEquivSelect
  ScalarMstatusModePreservation BoardMstatusSdPreservation.

Import ListNotations.
Open Scope Z_scope.

(** VS, XS, SPELP, SDT, UXL/SXL, GVA, MPV, MPELP and MDT. The
    source masks leave these unavailable bits at their reset values.
    Machine mstatus writes explicitly restore the XL fields. *)
Definition mstatus_configured_fixed_indices : list N :=
  [9; 10; 15; 16; 23; 24; 32; 33; 34; 35; 38; 39; 41; 42]%N.

Definition mstatus_configured_fixed_fields (word : word64) : Prop :=
  forall bit, In bit mstatus_configured_fixed_indices ->
    bv_bit word bit = bv_bit mstatus_hardwired_uxl_sxl bit.

Section ConfiguredStatusBit.
Variable bit : N.
Hypothesis Hfixed : In bit mstatus_configured_fixed_indices.

Local Ltac solve_fixed_index :=
  let Hin := fresh "Hin" in let Heq := fresh "Heq" in
  pose proof Hfixed as Hin;
  cbn [mstatus_configured_fixed_indices In] in Hin;
  repeat destruct Hin as [Heq | Hin]; try contradiction; subst bit;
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
  bv_bit ms bit = bv_bit mstatus_hardwired_uxl_sxl bit ->
  bv_bit (bv_or (bv_and ms (bv_not (Z_to_bv 64 0x0000000F00000000)))
    mstatus_hardwired_uxl_sxl) bit = bv_bit mstatus_hardwired_uxl_sxl bit.
Proof.
  intro Hold.
  rewrite bv_bit_or_64, bv_bit_and_64, bv_bit_not_64 by solve_fixed_index.
  rewrite Hold. destruct (bv_bit mstatus_hardwired_uxl_sxl bit).
  - apply orb_true_r.
  - reflexivity.
Qed.

Local Lemma fixed_status_legalize_mstatus old new :
  bv_bit old bit = bv_bit mstatus_hardwired_uxl_sxl bit ->
  bv_bit (legalize_mstatus old new) bit = bv_bit mstatus_hardwired_uxl_sxl bit.
Proof.
  intro Hold. unfold legalize_mstatus. rewrite fixed_status_sync.
  apply fixed_status_hardwired_xl.
  destruct (bool_decide _); rewrite ?fixed_status_set_field by solve_fixed_index;
    rewrite fixed_status_masked by solve_fixed_index; exact Hold.
Qed.

Local Lemma fixed_status_sstatus old new :
  bv_bit (mstatus_sync_sd (bv_masked_write old new sstatus_write_mask)) bit =
  bv_bit old bit.
Proof. rewrite fixed_status_sync. apply fixed_status_masked.
  solve_fixed_index. Qed.

Local Lemma fixed_status_dirty_fs cs : csr_fixed_status (dirty_fs cs) = csr_fixed_status cs.
Proof. unfold csr_fixed_status, dirty_fs. cbn [csr_mstatus]. rewrite fixed_status_sync. apply fixed_status_set_field; solve_fixed_index. Qed.

Local Ltac solve_fixed_status_write Hwrite Hold :=
  lazymatch type of Hwrite with
  | Some _ = Some _ =>
      injection Hwrite as <-;
      lazymatch goal with
      | |- csr_fixed_status (dirty_fs _) = _ => now rewrite fixed_status_dirty_fs
      | |- _ =>
          unfold csr_fixed_status; cbn [csr_mstatus];
          lazymatch goal with
          | |- bv_bit (legalize_mstatus _ _) _ = _ => now apply fixed_status_legalize_mstatus
          | |- bv_bit (mstatus_sync_sd (bv_masked_write _ _ _)) _ = _ =>
              now rewrite fixed_status_sstatus
          | |- _ => exact Hold
          end
      end
  | None = Some _ => discriminate Hwrite
  | (if ?cond then _ else _) = Some _ =>
      destruct cond; cbn beta iota zeta in Hwrite; solve_fixed_status_write Hwrite Hold
  | _ =>
      lazymatch goal with
      | p : positive |- _ =>
          destruct p; cbn beta iota zeta in Hwrite; solve_fixed_status_write Hwrite Hold
      | _ => fail 1 "Unsupported CSR write case"
      end
  end.

Local Lemma csr_write_preserves_fixed_status cs priv addr v cs' :
  csr_write cs priv addr v = Some cs' ->
  csr_fixed_status cs = bv_bit mstatus_hardwired_uxl_sxl bit ->
  csr_fixed_status cs' = bv_bit mstatus_hardwired_uxl_sxl bit.
Proof.
  intros Hwrite Hold. unfold csr_write in Hwrite.
  destruct (csr_is_readonly addr || negb (priv_le (csr_min_priv addr) priv))%bool;
    try discriminate Hwrite.
  destruct (bv_unsigned addr) as [|p|p]; cbn beta iota zeta in Hwrite;
    solve_fixed_status_write Hwrite Hold.
Qed.

Local Lemma fixed_status_set_trap_bit (ms : word64) i value :
  In i [1; 3; 5; 7; 8; 17]%N ->
  bv_bit (bv_set_bit ms i value) bit = bv_bit ms bit.
Proof.
  intro Hmutable. apply fixed_status_set_bit;
    cbn [In] in Hmutable;
    repeat destruct Hmutable as [Heq | Hmutable]; try contradiction;
    subst i; solve_fixed_index.
Qed.

Local Lemma fixed_status_set_mpp (ms : word64) (value : bv 2) :
  bv_bit (bv_set_field ms mstatus_MPP_lo value) bit = bv_bit ms bit.
Proof. apply fixed_status_set_field; solve_fixed_index. Qed.

Local Ltac fixed_status_updates :=
  repeat first [rewrite fixed_status_sync | rewrite fixed_status_set_mpp
    | rewrite fixed_status_set_trap_bit by (cbv [mstatus_MPRV_bit mstatus_SIE_bit
        mstatus_MIE_bit mstatus_SPIE_bit mstatus_MPIE_bit mstatus_SPP_bit In];
      repeat first [left; reflexivity | right])].

Local Lemma apply_trap_preserves_fixed_status h is_irq code tval :
  hart_fixed_status (apply_trap h is_irq code tval) = hart_fixed_status h.
Proof.
  unfold hart_fixed_status, csr_fixed_status, apply_trap, take_trap. cbn beta zeta.
  destruct (_ && _); cbn [bump_counters bump_counters_with set_counters hart_csr csr_mstatus]; fixed_status_updates; reflexivity.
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

Lemma hart_step_using_preserves_configured_status_bit `{FloatOps}
    translate E (emit : HartOutcome -> HartEvent -> E) cfg irqs mtime h ev h' :
  hart_step_using translate E emit cfg irqs mtime h ev h' ->
  hart_fixed_status h = bv_bit mstatus_hardwired_uxl_sxl bit ->
  hart_fixed_status h' = bv_bit mstatus_hardwired_uxl_sxl bit.
Proof.
  intros Hstep Hold. destruct Hstep; try exact Hold;
    try solve [now rewrite apply_trap_preserves_fixed_status];
    try solve [now rewrite waiting_preserves_fixed_status].
  all: try solve [unfold enter_wfi; destruct (cfg_wfi_is_nop cfg); exact Hold].
  all: unfold hart_fixed_status; try unfold h2 in *; try unfold h1 in *.
  all: try solve [lazymatch goal with
    | |- csr_fixed_status (hart_csr (apply_trap ?before ?is_irq ?code ?value)) = _ =>
        change (hart_fixed_status (apply_trap before is_irq code value) =
          bv_bit mstatus_hardwired_uxl_sxl bit);
        now rewrite apply_trap_preserves_fixed_status
    end].
  all: cbn [retire_to retire_csr_to set_pc set_csr set_tlb set_icache
    set_sbuf set_reservation set_wait write_freg bump_counters bump_counters_with
    set_counters hart_csr];
    repeat rewrite MisaPreservation.write_xreg_preserves_csr;
    cbn [set_csr hart_csr]; rewrite ?bump_preserves_fixed_status, ?bump_with_preserves_fixed_status,
      ?accrue_fflags_preserves_fixed_status, ?fixed_status_dirty_fs;
    try exact Hold.
  all: try match goal with
  | Hwrite : (if ?do_write then csr_write _ _ _ _ = Some _ else _) |- _ =>
      try unfold after; destruct do_write; cbn beta iota zeta in *;
      rewrite ?latch_preserves_fixed_status;
      first [eapply csr_write_preserves_fixed_status; eassumption | now rewrite Hwrite]
  end.
  all: unfold csr_fixed_status; cbn [csr_mstatus].
  all: try match goal with
    | |- context [if ?clear_mprv then bv_set_bit _ mstatus_MPRV_bit false else _] =>
        destruct clear_mprv
    end.
  all: fixed_status_updates; exact Hold.
Qed.

Theorem reachable_board_hart_configured_status_bit `{FloatOps} board pc dtb ram disk sectors sys :
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  board_harts_satisfy (fun h => hart_fixed_status h =
    bv_bit mstatus_hardwired_uxl_sxl bit) (sys_harts sys).
Proof.
  apply reachable_board_harts_satisfy.
  - intros h rsrv HFixedStatus. exact HFixedStatus.
  - intros hid before h ev h' Hstep Hfixed_status.
    unfold board_hart_step in Hstep.
    destruct (vb_sail_profile board); eapply hart_step_using_preserves_configured_status_bit; eassumption.
  - intros hid. apply fixed_status_sync.
Qed.
End ConfiguredStatusBit.



Definition hart_mstatus_configured_write_profile (h : HartState) : Prop :=
  mstatus_configured_fixed_fields (csr_mstatus (hart_csr h)) /\
  hart_scalar_mstatus_mode_legal h /\
  hart_mstatus_sd_synced h.

Theorem reachable_board_hart_mstatus_configured_write_profile `{FloatOps}
    board pc dtb ram disk sectors sys :
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  board_harts_satisfy hart_mstatus_configured_write_profile (sys_harts sys).
Proof.
  intros Hreach hid h Hlookup. split.
  - intros bit Hin.
    exact (reachable_board_hart_configured_status_bit bit Hin
      board pc dtb ram disk sectors sys Hreach hid h Hlookup).
  - split.
    + exact (reachable_system_scalar_mstatus_mode_legal board pc dtb ram disk sectors sys
        Hreach hid h Hlookup).
    + exact (reachable_system_mstatus_sd_synced board pc dtb ram disk sectors sys
        Hreach hid h Hlookup).
Qed.
