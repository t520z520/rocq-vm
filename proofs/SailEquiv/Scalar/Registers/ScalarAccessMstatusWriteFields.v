(** * Configured symbolic mstatus field and SD updates *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge
  BoardMstatusWriteProfile IrqEquivMtiComposition IrqEquivSelect PrivEquiv_MretSret.
From RocqVMProofs.SailEquiv Require ScalarMstatusModePreservation
  ScalarAccessSstatusWriteLift ScalarAccessSatpWriteMask.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance ST.Decidable_eq_ExtStatus.

(** The generated writable fields, before recomputing SD. The caller
    supplies the MPP field produced by configured privilege legalization. *)
Definition scalar_configured_mstatus_prefix (old value : word64) (mpp : bv 2) : word64 :=
  Sail._update_Mstatus_SIE
    (Sail._update_Mstatus_MIE
      (Sail._update_Mstatus_SPIE
        (Sail._update_Mstatus_MPIE
          (Sail._update_Mstatus_SPP
            (Sail._update_Mstatus_MPP
              (Sail._update_Mstatus_VS
                (Sail._update_Mstatus_FS
                  (Sail._update_Mstatus_XS
                    (Sail._update_Mstatus_MPRV
                      (Sail._update_Mstatus_SUM
                        (Sail._update_Mstatus_MXR
                          (Sail._update_Mstatus_TVM
                            (Sail._update_Mstatus_TW
                              (Sail._update_Mstatus_TSR
                                (Sail._update_Mstatus_SPELP
                                  (Sail._update_Mstatus_SDT
                                    (Sail._update_Mstatus_GVA
                                      (Sail._update_Mstatus_MPV
                                        (Sail._update_Mstatus_MPELP
                                          (Sail._update_Mstatus_MDT
                                            (old)
                                            (Z_to_bv 1 0))
                                          (Z_to_bv 1 0))
                                        (Z_to_bv 1 0))
                                      (Z_to_bv 1 0))
                                    (Z_to_bv 1 0))
                                  (Z_to_bv 1 0))
                                (Sail._get_Mstatus_TSR value))
                              (Sail._get_Mstatus_TW value))
                            (Sail._get_Mstatus_TVM value))
                          (Sail._get_Mstatus_MXR value))
                        (Sail._get_Mstatus_SUM value))
                      (Sail._get_Mstatus_MPRV value))
                    (Z_to_bv 2 0))
                  (Sail.legalize_extStatus Sail.plat_mstatus_legal_fs (Sail._get_Mstatus_FS value)))
                (Sail.legalize_extStatus Sail.plat_mstatus_legal_vs (Sail._get_Mstatus_VS value)))
              mpp)
            (Sail._get_Mstatus_SPP value))
          (Sail._get_Mstatus_MPIE value))
        (Sail._get_Mstatus_SPIE value))
      (Sail._get_Mstatus_MIE value))
    (Sail._get_Mstatus_SIE value).

Definition scalar_configured_mstatus_mpp (value : word64) : bv 2 :=
  let requested := bv_extract 11 2 value in
  if bool_decide (bv_unsigned requested = 2) then Z_to_bv 2 0 else requested.

Definition scalar_configured_mstatus_result (old value : word64) (mpp : bv 2) : word64 :=
  let updated := scalar_configured_mstatus_prefix old value mpp in
  let dirty :=
    Instances.generic_eq (Sail.extStatus_map_backwards (Sail._get_Mstatus_FS updated)) ST.Dirty ||
      (Instances.generic_eq (Sail.extStatus_map_backwards (Sail._get_Mstatus_XS updated)) ST.Dirty ||
       Instances.generic_eq (Sail.extStatus_map_backwards (Sail._get_Mstatus_VS updated)) ST.Dirty) in
  Sail._update_Mstatus_SD updated (Sail.bool_to_bit dirty).

Local Ltac solve_mstatus_prefix_bit Hold :=
  repeat match goal with
  | |- context [N.leb ?a ?b] =>
      let c := eval vm_compute in (N.leb a b) in change (N.leb a b) with c
  | |- context [N.ltb ?a ?b] =>
      let c := eval vm_compute in (N.ltb a b) in change (N.ltb a b) with c
  | |- context [bv_bit mstatus_writable_mask ?j] =>
      let v := eval vm_compute in (bv_bit mstatus_writable_mask j) in
      change (bv_bit mstatus_writable_mask j) with v
  end;
  cbn [andb];
  rewrite ?bv_bit_extract_gen by lia;
  first [reflexivity | symmetry; apply Hold;
    cbn [mstatus_configured_fixed_indices In]; repeat first [left; reflexivity | right]].

Theorem sail_configured_mstatus_prefix_agrees old value (mpp : bv 2) :
  mstatus_configured_fixed_fields old ->
  scalar_configured_mstatus_prefix old value mpp =
    bv_set_field (bv_masked_write old value mstatus_writable_mask) 11 mpp.
Proof.
  intro Hold. apply bv64_eq_by_testbit. intros j Hj.
  unfold scalar_configured_mstatus_prefix.
  cbn [Sail.legalize_extStatus Sail.plat_mstatus_legal_fs Sail.plat_mstatus_legal_vs
    Sail.extStatus_map_forwards].
  unfold Sail._update_Mstatus_MDT, Sail._update_Mstatus_MPELP, Sail._update_Mstatus_MPV, Sail._update_Mstatus_GVA, Sail._update_Mstatus_SDT,
    Sail._update_Mstatus_SPELP, Sail._update_Mstatus_TSR, Sail._update_Mstatus_TW, Sail._update_Mstatus_TVM, Sail._update_Mstatus_MXR,
    Sail._update_Mstatus_SUM, Sail._update_Mstatus_MPRV, Sail._update_Mstatus_XS,
    Sail._update_Mstatus_FS, Sail._update_Mstatus_VS, Sail._update_Mstatus_MPP,
    Sail._update_Mstatus_SPP, Sail._update_Mstatus_MPIE, Sail._update_Mstatus_SPIE, Sail._update_Mstatus_MIE,
    Sail._update_Mstatus_SIE,
    Sail._get_Mstatus_TSR, Sail._get_Mstatus_TW,
    Sail._get_Mstatus_TVM, Sail._get_Mstatus_MXR, Sail._get_Mstatus_SUM, Sail._get_Mstatus_MPRV,
    Sail._get_Mstatus_FS, Sail._get_Mstatus_SPP,
    Sail._get_Mstatus_MPIE, Sail._get_Mstatus_SPIE, Sail._get_Mstatus_MIE, Sail._get_Mstatus_SIE, update_subrange_vec_dec, subrange_vec_dec.
  rewrite !autocast_refl. unfold to_word_idx. rewrite !MachineWord.cast_idx_refl.
  change (bv_bit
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
                                              old
                                              42%N (Z_to_bv 1 0))
                                            41%N (Z_to_bv 1 0))
                                          39%N (Z_to_bv 1 0))
                                        38%N (Z_to_bv 1 0))
                                      24%N (Z_to_bv 1 0))
                                    23%N (Z_to_bv 1 0))
                                  22%N (bv_extract 22%N 1%N value))
                                21%N (bv_extract 21%N 1%N value))
                              20%N (bv_extract 20%N 1%N value))
                            19%N (bv_extract 19%N 1%N value))
                          18%N (bv_extract 18%N 1%N value))
                        17%N (bv_extract 17%N 1%N value))
                      15%N (Z_to_bv 2 0))
                    13%N (bv_extract 13%N 2%N value))
                  9%N (Z_to_bv 2 0))
                11%N mpp)
              8%N (bv_extract 8%N 1%N value))
            7%N (bv_extract 7%N 1%N value))
          5%N (bv_extract 5%N 1%N value))
        3%N (bv_extract 3%N 1%N value))
      1%N (bv_extract 1%N 1%N value)) j
    = bv_bit (bv_set_field (bv_masked_write old value mstatus_writable_mask) 11 mpp) j).
  rewrite !update_slice_eq_bv_set_field, !bv_bit_bv_set_field by lia.
  rewrite ScalarAccessSstatusWriteLift.status_masked_write_bit by exact Hj.
  assert (Hcases : In j (map N.of_nat (seq 0 64))).
  { rewrite <- (N2Nat.id j) at 1. apply in_map. apply in_seq. lia. }
  cbn in Hcases.
  do 64 (destruct Hcases as [Hcase | Hcases];
    [subst j; solve_mstatus_prefix_bit Hold |]).
  contradiction.
Qed.

Lemma source_mstatus_mpp_write_field old value :
  bv_extract 11 2 (bv_masked_write old value mstatus_writable_mask) =
  bv_extract 11 2 value.
Proof.
  apply ScalarMstatusModePreservation.scalar_mstatus_mpp_bits;
    rewrite ScalarAccessSstatusWriteLift.status_masked_write_bit by lia; reflexivity.
Qed.

Theorem source_mstatus_written_fields_preserve_profile old value (mpp : bv 2) :
  mstatus_configured_fixed_fields old ->
  mstatus_configured_fixed_fields (bv_set_field (bv_masked_write old value mstatus_writable_mask) 11 mpp).
Proof.
  intros Hold bit Hin. pose proof (Hold bit Hin) as Hbit.
  cbn [mstatus_configured_fixed_indices In] in Hin.
  repeat destruct Hin as [Heq | Hin]; try contradiction; subst bit;
    rewrite bv_bit_bv_set_field by lia;
    lazymatch type of Hbit with
    | bv_bit _ ?index = _ =>
        change (bv_bit (bv_masked_write old value mstatus_writable_mask) index =
          bv_bit mstatus_hardwired_uxl_sxl index)
    end;
    rewrite ScalarAccessSstatusWriteLift.status_masked_write_bit by lia; exact Hbit.
Qed.

Lemma source_mstatus_set_existing_mpp (word : word64) :
  bv_set_field word 11 (bv_extract 11 2 word) = word.
Proof.
  rewrite <- (update_slice_eq_bv_set_field word 11%N 2%N _ ltac:(lia)).
  apply ScalarAccessSatpWriteMask.satp_update_extracted_field. lia.
Qed.

Theorem source_mstatus_legalize_syncs_configured_prefix old value :
  mstatus_configured_fixed_fields old ->
  legalize_mstatus old value =
    mstatus_sync_sd (scalar_configured_mstatus_prefix old value (scalar_configured_mstatus_mpp value)).
Proof.
  intro Hold. rewrite sail_configured_mstatus_prefix_agrees by exact Hold.
  unfold legalize_mstatus, scalar_configured_mstatus_mpp. cbn zeta.
  pose proof (source_mstatus_mpp_write_field old value) as Hmpp.
  assert (Hguard : bool_decide
    (bv_unsigned (bv_extract 11 2 (bv_masked_write old value mstatus_writable_mask)) = 2) =
    bool_decide (bv_unsigned (bv_extract 11 2 value) = 2)).
  { apply Bool.eq_true_iff_eq. rewrite !bool_decide_eq_true.
    pose proof (f_equal (@bv_unsigned 2) Hmpp) as Hunsigned.
    now rewrite Hunsigned. }
  rewrite Hguard.
  destruct (bool_decide (bv_unsigned (bv_extract 11 2 value) = 2)).
  - rewrite ScalarAccessSstatusWriteLift.mstatus_configured_xl_restore; [reflexivity|].
    now apply source_mstatus_written_fields_preserve_profile.
  - rewrite <- Hmpp, source_mstatus_set_existing_mpp.
    rewrite ScalarAccessSstatusWriteLift.mstatus_configured_xl_restore; [reflexivity|].
    intros bit Hin.
    pose proof (Hold bit Hin) as Hbit.
    cbn [mstatus_configured_fixed_indices In] in Hin.
    repeat destruct Hin as [Heq | Hin]; try contradiction; subst bit;
      rewrite ScalarAccessSstatusWriteLift.status_masked_write_bit by lia; exact Hbit.
Qed.
