(** * The source board preserves the non-virtualized mstatus.GVA bit *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import base decidable gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MisaPreservation BoardHartInvariant PrivEquiv_MretSret IrqEquivSelect.

Open Scope Z_scope.

Local Definition csr_gva (cs : CsrState) : bool := bv_bit (csr_mstatus cs) 38.
Local Definition hart_gva (h : HartState) : bool := csr_gva (hart_csr h).

Local Lemma gva_set_bit (ms : word64) i b : (i < 64)%N -> i <> 38%N ->
  bv_bit (bv_set_bit ms i b) 38 = bv_bit ms 38.
Proof.
  intros Hi Hother. rewrite bv_bit_bv_set_bit by lia.
  now rewrite (proj2 (N.eqb_neq _ _) Hother).
Qed.

Local Lemma gva_set_field (n : N) (ms : word64) off (value : bv n) :
  (off + n <= 38)%N ->
  bv_bit (bv_set_field ms off value) 38 = bv_bit ms 38.
Proof.
  intro Hbound. rewrite bv_bit_bv_set_field by lia.
  now rewrite (proj2 (N.ltb_ge _ _) Hbound), andb_false_r.
Qed.

Local Lemma gva_sync ms :
  bv_bit (mstatus_sync_sd ms) 38 = bv_bit ms 38.
Proof. unfold mstatus_sync_sd, mstatus_SD_bit. apply gva_set_bit; lia. Qed.

Local Lemma gva_masked (old new mask : word64) :
  bv_bit mask 38 = false ->
  bv_bit (bv_masked_write old new mask) 38 = bv_bit old 38.
Proof.
  intro Hmask. unfold bv_masked_write.
  rewrite bv_bit_or_64, !bv_bit_and_64, bv_bit_not_64 by lia.
  now rewrite Hmask, andb_false_r, andb_true_r, orb_false_r.
Qed.

Local Lemma gva_hardwired_xl (ms : word64) :
  bv_bit (bv_or (bv_and ms (bv_not (Z_to_bv 64 0x0000000F00000000)))
    mstatus_hardwired_uxl_sxl) 38 = bv_bit ms 38.
Proof.
  rewrite bv_bit_or_64, bv_bit_and_64, bv_bit_not_64 by lia.
  change ((bv_bit ms 38 && negb false || false)%bool = bv_bit ms 38).
  now rewrite andb_true_r, orb_false_r.
Qed.

Local Lemma gva_legalize_mstatus old new :
  bv_bit (legalize_mstatus old new) 38 = bv_bit old 38.
Proof.
  unfold legalize_mstatus. rewrite gva_sync, gva_hardwired_xl.
  destruct (bool_decide _); rewrite ?gva_set_field by lia;
    now apply gva_masked.
Qed.

Local Lemma gva_sstatus old new :
  bv_bit (mstatus_sync_sd (bv_masked_write old new sstatus_write_mask)) 38 =
  bv_bit old 38.
Proof. rewrite gva_sync. now apply gva_masked. Qed.

Local Lemma gva_dirty_fs cs : csr_gva (dirty_fs cs) = csr_gva cs.
Proof. unfold csr_gva, dirty_fs. cbn [csr_mstatus]. rewrite gva_sync. apply gva_set_field. lia. Qed.

Local Ltac solve_gva_write Hwrite :=
  lazymatch type of Hwrite with
  | Some _ = Some _ =>
      injection Hwrite as <-;
      lazymatch goal with
      | |- csr_gva (dirty_fs _) = _ => rewrite gva_dirty_fs; reflexivity
      | |- _ =>
          unfold csr_gva; cbn [csr_mstatus];
          lazymatch goal with
          | |- bv_bit (legalize_mstatus _ _) _ = _ => apply gva_legalize_mstatus
          | |- bv_bit (mstatus_sync_sd (bv_masked_write _ _ _)) _ = _ => apply gva_sstatus
          | |- _ => reflexivity
          end
      end
  | None = Some _ => discriminate Hwrite
  | (if ?cond then _ else _) = Some _ =>
      destruct cond; cbn beta iota zeta in Hwrite; solve_gva_write Hwrite
  | _ =>
      lazymatch goal with
      | p : positive |- _ =>
          destruct p; cbn beta iota zeta in Hwrite; solve_gva_write Hwrite
      | _ => let t := type of Hwrite in fail 1 "Unsupported CSR write case:" t
      end
  end.

Local Lemma csr_write_preserves_gva cs priv addr v cs' :
  csr_write cs priv addr v = Some cs' -> csr_gva cs' = csr_gva cs.
Proof.
  intro Hwrite. unfold csr_write in Hwrite.
  destruct (csr_is_readonly addr || negb (priv_le (csr_min_priv addr) priv))%bool;
    try discriminate Hwrite.
  destruct (bv_unsigned addr) as [|p|p]; cbn beta iota zeta in Hwrite;
    solve_gva_write Hwrite.
Qed.

Local Ltac gva_updates :=
  repeat first [rewrite gva_sync | rewrite gva_set_bit by (reflexivity || discriminate)
               | rewrite gva_set_field by (try unfold mstatus_MPP_lo; lia)];
  reflexivity.

Local Lemma apply_trap_preserves_gva h is_irq code tval :
  hart_gva (apply_trap h is_irq code tval) = hart_gva h.
Proof.
  unfold hart_gva, csr_gva, apply_trap, take_trap. cbn beta zeta.
  destruct (_ && _); cbn [bump_counters bump_counters_with set_counters hart_csr csr_mstatus]; gva_updates.
Qed.

Local Lemma waiting_preserves_gva irqs mtime h :
  hart_gva (step_waiting_wfi irqs mtime h) = hart_gva h.
Proof.
  unfold step_waiting_wfi.
  destruct (bool_decide _), (irq_exit_wfi irqs), (wfi_tw_fault h);
    try reflexivity; apply apply_trap_preserves_gva.
Qed.

Local Lemma accrue_fflags_preserves_gva cs flags :
  csr_gva (accrue_fflags cs flags) = csr_gva cs.
Proof.
  unfold accrue_fflags. cbn beta zeta.
  destruct (bool_decide _); [now rewrite gva_dirty_fs | reflexivity].
Qed.

Local Lemma latch_preserves_gva addr mtime before after :
  csr_gva (csr_latch_stip_on_stce_disable addr mtime before after) = csr_gva after.
Proof. unfold csr_latch_stip_on_stce_disable. destruct (_ && _); reflexivity. Qed.

Local Lemma bump_preserves_gva retired cs :
  csr_gva (bump_counters retired cs) = csr_gva cs.
Proof. reflexivity. Qed.

Local Lemma bump_with_preserves_gva cycle retired cs :
  csr_gva (bump_counters_with cycle retired cs) = csr_gva cs.
Proof. reflexivity. Qed.

Lemma hart_step_using_preserves_gva `{FloatOps}
    translate E (emit : HartOutcome -> HartEvent -> E) cfg irqs mtime h ev h' :
  hart_step_using translate E emit cfg irqs mtime h ev h' ->
  hart_gva h' = hart_gva h.
Proof.
  intros Hstep. destruct Hstep; try reflexivity;
    try solve [apply apply_trap_preserves_gva]; try solve [apply waiting_preserves_gva].
  all: try solve [unfold enter_wfi; destruct (cfg_wfi_is_nop cfg); reflexivity].
  all: try solve [unfold hart_gva, csr_gva, exec_mret; cbn beta zeta;
    destruct (negb (bool_decide (_ = PrivM)));
    cbn [bump_counters bump_counters_with set_counters hart_csr csr_mstatus]; gva_updates].
  all: try solve [unfold hart_gva, csr_gva, exec_sret; cbn beta zeta;
    cbn [bump_counters bump_counters_with set_counters hart_csr csr_mstatus]; gva_updates].
  all: unfold hart_gva; try unfold h2 in *; try unfold h1 in *.
  all: try solve [lazymatch goal with
    | |- csr_gva (hart_csr (apply_trap ?before ?is_irq ?code ?value)) = _ =>
        change (hart_gva (apply_trap before is_irq code value) = hart_gva h);
        rewrite apply_trap_preserves_gva; reflexivity
    end].
  all: cbn [retire_to retire_csr_to set_pc set_csr set_tlb set_icache
    set_sbuf set_reservation set_wait write_freg bump_counters bump_counters_with
    set_counters hart_csr];
    repeat rewrite MisaPreservation.write_xreg_preserves_csr;
    cbn [set_csr hart_csr]; rewrite ?bump_preserves_gva, ?bump_with_preserves_gva,
      ?accrue_fflags_preserves_gva, ?gva_dirty_fs;
    try reflexivity.
  all: try match goal with
  | Hwrite : (if ?do_write then csr_write _ _ _ _ = Some _ else _) |- _ =>
      try unfold after; destruct do_write; cbn beta iota zeta in *;
      rewrite ?latch_preserves_gva;
      first [eapply csr_write_preserves_gva; eassumption | now rewrite Hwrite]
  end.
Qed.

Theorem reachable_board_hart_gva_clear `{FloatOps} board pc dtb ram disk sectors sys :
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  board_harts_satisfy (fun h => bv_bit (csr_mstatus (hart_csr h)) 38 = false) (sys_harts sys).
Proof.
  apply reachable_board_harts_satisfy.
  - intros h rsrv HGva. exact HGva.
  - intros hid before h ev h' Hstep Hgva.
    change (hart_gva h' = false).
    unfold board_hart_step in Hstep.
    destruct (vb_sail_profile board);
      rewrite (hart_step_using_preserves_gva _ _ _ _ _ _ _ _ _ Hstep); exact Hgva.
  - intros hid. reflexivity.
Qed.
