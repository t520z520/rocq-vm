(** * The supervisor interrupt-enable write mask. *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate IrqEquivTimer
  PrivEquiv_MretSret IrqEquivMtiComposition IrqEquivSelect ScalarMstatusModePreservation
  ScalarAccessMieGeneralMask ScalarAccessSieRead.

Open Scope Z_scope.

Local Definition sie_select_field (old delegation value : word64) (bit : N) : bv 1 :=
  if @eq_vec 1 (bv_extract bit 1 delegation) ('b"1")
  then bv_extract bit 1 value
  else bv_extract bit 1 old.

Local Lemma sie_select_field_bit old delegation value bit :
  bv_bit (sie_select_field old delegation value bit) 0 =
  if bv_bit delegation bit then bv_bit value bit else bv_bit old bit.
Proof.
  unfold sie_select_field.
  assert (Hdelegation : @eq_vec 1 (bv_extract bit 1 delegation) ('b"1") =
      bv_bit delegation bit).
  { apply Bool.eq_true_iff_eq. rewrite eq_vec_true_iff.
    split.
    - intro H. apply (f_equal (fun field : bv 1 => bv_bit field 0)) in H.
      rewrite bv_bit_extract_gen, N.add_0_r in H by lia. exact H.
    - intro H. apply bv1_eq_of_bit.
      rewrite bv_bit_extract_gen, N.add_0_r by lia. exact H. }
  rewrite Hdelegation.
  destruct (bv_bit delegation bit); rewrite bv_bit_extract_gen by lia;
    now rewrite N.add_0_r.
Qed.

Local Ltac solve_sie_lift_selected_bit :=
  match goal with
  | |- bv_bit sail_platform_mask ?index && _ = _ =>
    replace (bv_bit sail_platform_mask index) with true by reflexivity
  end;
  cbn [N.eqb Pos.eqb orb andb];
  apply sie_select_field_bit.

Theorem sail_sie_lift_mask_agrees (old delegation value : word64) :
  mie_write_old_supported old ->
  sail_supported_mask (Sail.lift_sie old delegation value) =
    bv_masked_write old value (bv_and mie_mask delegation).
Proof.
  intros Hsupported.
  apply bv64_eq_by_testbit. intros j Hj.
  unfold sail_supported_mask.
  rewrite bv_bit_and_vec, ScalarMstatusModePreservation.scalar_mstatus_masked_bit,
    bv_bit_and_64 by exact Hj.
  unfold Sail.lift_sie, Sail._update_Minterrupts_LCOFI, Sail._update_Minterrupts_SSI,
    Sail._update_Minterrupts_MSI, Sail._update_Minterrupts_STI, Sail._update_Minterrupts_MTI,
    Sail._update_Minterrupts_SEI, Sail._update_Minterrupts_MEI,
    Sail._get_Minterrupts_LCOFI, Sail._get_Minterrupts_SSI, Sail._get_Minterrupts_MSI,
    Sail._get_Minterrupts_STI, Sail._get_Minterrupts_MTI, Sail._get_Minterrupts_SEI,
    Sail._get_Minterrupts_MEI, Sail._get_Sinterrupts_LCOFI, Sail._get_Sinterrupts_SSI,
    Sail._get_Sinterrupts_MSI, Sail._get_Sinterrupts_STI, Sail._get_Sinterrupts_MTI,
    Sail._get_Sinterrupts_SEI, Sail._get_Sinterrupts_MEI, update_subrange_vec_dec,
    subrange_vec_dec.
  rewrite !autocast_refl. unfold to_word_idx.
  rewrite !MachineWord.cast_idx_refl.
  change ((bv_bit sail_platform_mask j && bv_bit
      (MachineWord.update_slice
        (MachineWord.update_slice
          (MachineWord.update_slice
            (MachineWord.update_slice
              (MachineWord.update_slice
                (MachineWord.update_slice
                  (MachineWord.update_slice
                    old
                    11%N (sie_select_field old delegation value 11%N))
                  9%N (sie_select_field old delegation value 9%N))
                7%N (sie_select_field old delegation value 7%N))
              5%N (sie_select_field old delegation value 5%N))
            3%N (sie_select_field old delegation value 3%N))
          1%N (sie_select_field old delegation value 1%N))
        13%N (sie_select_field old delegation value 13%N)) j)%bool =
    if (bv_bit mie_mask j && bv_bit delegation j)%bool then bv_bit value j else bv_bit old j).
  rewrite !update_slice_eq_bv_set_field, !ScalarAccessMieGeneralMask.mie_update_bit by lia.
  rewrite ScalarAccessMieGeneralMask.mie_mask_bits.
  destruct (N.eqb_spec j 1) as [->|H1]; [solve_sie_lift_selected_bit|].
  destruct (N.eqb_spec j 3) as [->|H3]; [solve_sie_lift_selected_bit|].
  destruct (N.eqb_spec j 5) as [->|H5]; [solve_sie_lift_selected_bit|].
  destruct (N.eqb_spec j 7) as [->|H7]; [solve_sie_lift_selected_bit|].
  destruct (N.eqb_spec j 9) as [->|H9]; [solve_sie_lift_selected_bit|].
  destruct (N.eqb_spec j 11) as [->|H11]; [solve_sie_lift_selected_bit|].
  assert (Hold : bv_bit old j = false).
  { apply Hsupported. rewrite ScalarAccessMieGeneralMask.mie_mask_bits.
    rewrite (proj2 (N.eqb_neq j 1) H1), (proj2 (N.eqb_neq j 3) H3),
      (proj2 (N.eqb_neq j 5) H5), (proj2 (N.eqb_neq j 7) H7),
      (proj2 (N.eqb_neq j 9) H9), (proj2 (N.eqb_neq j 11) H11).
    reflexivity. }
  cbn [orb andb].
  rewrite Hold.
  destruct (N.eqb_spec j 13) as [->|H13].
  - change (bv_bit sail_platform_mask 13) with false. reflexivity.
  - destruct (bv_bit sail_platform_mask j); reflexivity.
Qed.

Theorem sail_legalize_sie_agrees fallback s old delegation value :
  mie_write_old_supported old ->
  exists tr, sail_run (with_registers fallback) (Sail.legalize_sie old delegation value) s
    (bv_masked_write old value (bv_and mie_mask delegation)) s tr.
Proof.
  intro Hsupported.
  unfold Sail.legalize_sie, Sail.Mk_Sinterrupts.
  destruct (supported_mask_any_runs fallback s (Sail.lift_sie old delegation value)) as (tr & Hrun).
  exists tr.
  exact (eq_ind (sail_supported_mask (Sail.lift_sie old delegation value))
    (fun result => sail_run (with_registers fallback)
      (Sail.supported_interrupts_mask (Sail.lift_sie old delegation value)) s result s tr)
    Hrun (bv_masked_write old value (bv_and mie_mask delegation))
    (sail_sie_lift_mask_agrees old delegation value Hsupported)).
Qed.

Theorem source_and_sail_sie_legalization_agree fallback cs s value :
  mie_write_old_supported (csr_mie cs) ->
  exists cs' tr,
    csr_write cs PrivM scalar_sie_addr value = Some cs' /\
    sail_run (with_registers fallback)
      (Sail.legalize_sie (csr_mie cs) (csr_mideleg cs) value)
      s (csr_mie cs') s tr.
Proof.
  intro Hsupported.
  assert (Hsource : exists cs',
    csr_write cs PrivM scalar_sie_addr value = Some cs' /\
    csr_mie cs' = bv_masked_write (csr_mie cs) value (bv_and mie_mask (csr_mideleg cs))).
  { eexists. split; reflexivity. }
  destruct Hsource as (cs' & Hwrite & Hmie).
  destruct (sail_legalize_sie_agrees fallback s (csr_mie cs) (csr_mideleg cs)
    value Hsupported) as (tr & Hrun).
  exists cs', tr. split; [exact Hwrite | now rewrite Hmie].
Qed.
