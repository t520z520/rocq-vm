(** * Symbolic machine sstatus legalization through the mstatus write core *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailBareTranslate
  CsrEquiv_PlainRw CsrEquiv_Mstatus BoardMstatusWriteProfile
  IrqEquivMtiComposition IrqEquivSelect PrivEquiv_MretSret.
From RocqVMProofs.SailEquiv Require ScalarMstatusModePreservation ScalarAccessSatpWriteMask.

Import ListNotations.
Open Scope Z_scope.

Local Lemma status_masked_write_bit (old value mask : word64) (bit : N) :
  (bit < 64)%N ->
  bv_bit (bv_masked_write old value mask) bit =
    if bv_bit mask bit then bv_bit value bit else bv_bit old bit.
Proof.
  intro Hbit. unfold bv_masked_write.
  rewrite bv_bit_or_64, !bv_bit_and_64, bv_bit_not_64 by exact Hbit.
  destruct (bv_bit mask bit);
    now rewrite ?andb_true_r, ?andb_false_r, ?orb_true_r, ?orb_false_r.
Qed.

Local Ltac solve_sstatus_lift_bit Hsd :=
  repeat match goal with
  | |- context [N.leb ?a ?b] =>
      let c := eval vm_compute in (N.leb a b) in change (N.leb a b) with c
  | |- context [N.ltb ?a ?b] =>
      let c := eval vm_compute in (N.ltb a b) in change (N.ltb a b) with c
  | |- context [bv_bit mstatus_writable_mask ?j] =>
      let v := eval vm_compute in (bv_bit mstatus_writable_mask j) in
      change (bv_bit mstatus_writable_mask j) with v
  | |- context [bv_bit sstatus_write_mask ?j] =>
      let v := eval vm_compute in (bv_bit sstatus_write_mask j) in
      change (bv_bit sstatus_write_mask j) with v
  end;
  cbn [andb];
  rewrite ?bv_bit_extract_gen, ?Hsd by lia;
  reflexivity.

Theorem sail_lift_sstatus_writable_mask old value :
  bv_masked_write old (Sail.lift_sstatus old value) mstatus_writable_mask =
  bv_masked_write old value sstatus_write_mask.
Proof.
  apply bv64_eq_by_testbit. intros j Hj.
  rewrite !status_masked_write_bit by exact Hj.
  unfold Sail.lift_sstatus. cbn beta zeta.
  lazymatch goal with
  | |- context [Sail.bool_to_bit ?dirty] => set (sd := (Sail.bool_to_bit dirty : bv 1))
  end.
  pose (sd_word := MachineWord.update_slice old 63%N sd).
  assert (Hsd : forall i : N, (i < 63)%N -> bv_bit sd_word i = bv_bit old i).
  { intros i Hi. unfold sd_word.
    transitivity (bv_bit (bv_set_field old 63%N sd) i).
    - apply (f_equal (fun w : word64 => bv_bit w i)).
      exact (update_slice_eq_bv_set_field old 63%N 1%N sd ltac:(lia)).
    - rewrite bv_bit_bv_set_field by lia.
      rewrite (proj2 (N.leb_gt _ _) Hi). reflexivity. }
  unfold Sail._update_Mstatus_SD, Sail._update_Mstatus_UXL, Sail._update_Mstatus_SDT, Sail._update_Mstatus_SPELP,
     Sail._update_Mstatus_MXR, Sail._update_Mstatus_SUM, Sail._update_Mstatus_XS, Sail._update_Mstatus_FS,
     Sail._update_Mstatus_VS, Sail._update_Mstatus_SPP, Sail._update_Mstatus_SPIE, Sail._update_Mstatus_SIE,
    Sail._get_Sstatus_UXL, Sail._get_Sstatus_SDT, Sail._get_Sstatus_SPELP, Sail._get_Sstatus_MXR,
     Sail._get_Sstatus_SUM, Sail._get_Sstatus_XS, Sail._get_Sstatus_FS, Sail._get_Sstatus_VS, Sail._get_Sstatus_SPP,
     Sail._get_Sstatus_SPIE, Sail._get_Sstatus_SIE, update_subrange_vec_dec, subrange_vec_dec.
  rewrite !autocast_refl. unfold to_word_idx. rewrite !MachineWord.cast_idx_refl.
  change ((if bv_bit mstatus_writable_mask j then bv_bit
       (MachineWord.update_slice
         (MachineWord.update_slice
           (MachineWord.update_slice
             (MachineWord.update_slice
               (MachineWord.update_slice
                 (MachineWord.update_slice
                   (MachineWord.update_slice
                     (MachineWord.update_slice
                       (MachineWord.update_slice
                         (MachineWord.update_slice
                           (MachineWord.update_slice
                             sd_word
                             32%N (bv_extract 32%N 2%N value))
                           24%N (bv_extract 24%N 1%N value))
                         23%N (bv_extract 23%N 1%N value))
                       19%N (bv_extract 19%N 1%N value))
                     18%N (bv_extract 18%N 1%N value))
                   15%N (bv_extract 15%N 2%N value))
                 13%N (bv_extract 13%N 2%N value))
               9%N (bv_extract 9%N 2%N value))
             8%N (bv_extract 8%N 1%N value))
           5%N (bv_extract 5%N 1%N value))
         1%N (bv_extract 1%N 1%N value)) j
    else bv_bit old j) =
    (if bv_bit sstatus_write_mask j then bv_bit value j else bv_bit old j)).
  rewrite !update_slice_eq_bv_set_field, !bv_bit_bv_set_field by lia.
  assert (Hcases : In j (map N.of_nat (seq 0 64))).
  { rewrite <- (N2Nat.id j) at 1. apply in_map. apply in_seq. lia. }
  cbn in Hcases.
  do 64 (destruct Hcases as [Hcase | Hcases];
    [subst j; solve_sstatus_lift_bit Hsd |]).
  contradiction.
Qed.

Local Lemma sstatus_write_mask_fixed_bit bit :
  In bit mstatus_configured_fixed_indices -> bv_bit sstatus_write_mask bit = false.
Proof.
  unfold mstatus_configured_fixed_indices.
  intro Hin. cbn [In] in Hin.
  repeat destruct Hin as [Heq | Hin]; try contradiction;
    subst bit; reflexivity.
Qed.

Local Lemma mstatus_configured_xl_restore old :
  mstatus_configured_fixed_fields old ->
  bv_or (bv_and old (bv_not (Z_to_bv 64 0x0000000f00000000))) mstatus_hardwired_uxl_sxl = old.
Proof.
  intros Hold. apply bv64_eq_by_testbit. intros j Hj.
  rewrite bv_bit_or_64, bv_bit_and_64, bv_bit_not_64 by exact Hj.
  assert (Hcases : In j (map N.of_nat (seq 0 64))).
  { rewrite <- (N2Nat.id j) at 1. apply in_map. apply in_seq. lia. }
  cbn in Hcases.
  do 64 (destruct Hcases as [Hcase | Hcases]; [subst j;
    lazymatch goal with
    | |- ((_ && negb (bv_bit (Z_to_bv 64 0x0000000f00000000) ?bit)) ||
         bv_bit mstatus_hardwired_uxl_sxl ?bit)%bool = _ =>
      let mask := eval vm_compute in (bv_bit (Z_to_bv 64 0x0000000f00000000) bit) in
      let v := eval vm_compute in (bv_bit mstatus_hardwired_uxl_sxl bit) in
      change (bv_bit (Z_to_bv 64 0x0000000f00000000) bit) with mask;
      change (bv_bit mstatus_hardwired_uxl_sxl bit) with v;
      cbn [negb];
      first [now rewrite andb_true_r, orb_false_r |
        rewrite andb_false_r; symmetry; apply Hold;
        cbn [mstatus_configured_fixed_indices In]; repeat first [left; reflexivity | right]]
    end |]).
  contradiction.
Qed.

Theorem source_mstatus_legalize_after_sstatus_lift old value :
  mstatus_configured_fixed_fields old ->
  bv_unsigned (bv_extract 11 2 old) <> 2 ->
  legalize_mstatus old (Sail.lift_sstatus old value) = sstatus_write_val old value.
Proof.
  intros Hold Hmpp. unfold legalize_mstatus, sstatus_write_val. cbn zeta.
  rewrite !sail_lift_sstatus_writable_mask.
  assert (Hmpp_preserved : bv_extract 11 2 (bv_masked_write old value sstatus_write_mask) =
    bv_extract 11 2 old).
  { apply ScalarMstatusModePreservation.scalar_mstatus_mpp_bits;
      rewrite status_masked_write_bit by lia; reflexivity. }
  lazymatch goal with
  | |- context [bool_decide ?reserved] =>
      assert (Hguard : ~ reserved);
      [ change (bv_unsigned (bv_extract 11 2 (bv_masked_write old value sstatus_write_mask)) <> 2);
        intro Hbad; apply Hmpp;
        exact (eq_trans (eq_sym (f_equal (@bv_unsigned 2) Hmpp_preserved)) Hbad)
      | rewrite (bool_decide_false reserved Hguard); cbn iota ]
  end.
  rewrite mstatus_configured_xl_restore; [reflexivity |].
  intros bit Hin.
  rewrite status_masked_write_bit, sstatus_write_mask_fixed_bit by
    first [exact Hin | unfold mstatus_configured_fixed_indices in Hin;
      cbn [In] in Hin; repeat destruct Hin as [Heq | Hin]; try contradiction;
      subst bit; lia].
  exact (Hold bit Hin).
Qed.

Local Lemma sail_sstatus_sdt_update_same value :
  Sail._update_Sstatus_SDT value (Sail._get_Sstatus_SDT value) = value.
Proof.
  unfold Sail._update_Sstatus_SDT, Sail._get_Sstatus_SDT, update_subrange_vec_dec, subrange_vec_dec.
  rewrite !autocast_refl. unfold to_word_idx. rewrite !MachineWord.cast_idx_refl.
  change (MachineWord.update_slice value 24%N (bv_extract 24%N 1%N value) = value).
  apply ScalarAccessSatpWriteMask.satp_update_extracted_field. lia.
Qed.

Theorem sail_nonvirtual_sstatus_legalize_lifts old value :
  Sail.legalize_sstatus old value false =
  Sail.legalize_mstatus old (Sail.lift_sstatus old value).
Proof.
  unfold Sail.legalize_sstatus, Sail.Mk_Sstatus.
  assert (Hguard : forall m : ST.M bool,
    ST.Defs.and_boolM (ST.returnM false) m = ST.returnM false) by (intro m; reflexivity).
  rewrite zero_extend_64_id, Hguard, bind_returnM_m.
  cbn beta iota zeta. now rewrite sail_sstatus_sdt_update_same.
Qed.

Theorem sail_configured_sstatus_legalize_using_mstatus fallback s old value :
  mstatus_configured_fixed_fields old ->
  bv_unsigned (bv_extract 11 2 old) <> 2 ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.legalize_mstatus old (Sail.lift_sstatus old value)) s
    (legalize_mstatus old (Sail.lift_sstatus old value)) s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.legalize_sstatus old value false) s (sstatus_write_val old value) s tr.
Proof.
  intros Hfixed Hmpp Hrun. rewrite sail_nonvirtual_sstatus_legalize_lifts.
  now rewrite (source_mstatus_legalize_after_sstatus_lift old value Hfixed Hmpp) in Hrun.
Qed.
