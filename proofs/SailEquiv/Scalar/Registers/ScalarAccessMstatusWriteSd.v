(** * Configured mstatus dirty/SD recomputation *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge
  BoardMstatusWriteProfile ScalarAccessMstatusWriteFields PrivEquiv_MretSret.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance ST.Decidable_eq_ExtStatus.

Local Lemma status_extract_pair_zero (word : word64) (off : N) :
  bv_bit word off = false ->
  bv_bit word (N.succ off) = false ->
  bv_extract off 2 word = Z_to_bv 2 0.
Proof.
  unfold bv_bit. intros Hlo Hhi.
  apply bv_eq, Z.bits_inj_iff'; intros index Hindex.
  rewrite bv_extract_unsigned.
  change (bv_unsigned (Z_to_bv 2 0)) with 0.
  rewrite Z.bits_0.
  unfold bv_wrap, bv_modulus. change (Z.of_N 2) with 2.
  rewrite Z.testbit_mod_pow2 by lia.
  destruct (Z.ltb_spec index 2) as [Hsmall | Hlarge]; [|reflexivity].
  rewrite Z.shiftr_spec by lia.
  assert (Hcases : index = 0 \/ index = 1) by lia.
  destruct Hcases as [-> | ->].
  - first [now rewrite Z.add_0_l | now rewrite Z.add_0_r].
  - rewrite N2Z.inj_succ in Hhi.
    first [exact Hhi | rewrite Z.add_comm; exact Hhi].
Qed.

Local Lemma configured_mstatus_get_vs_zero word :
  mstatus_configured_fixed_fields word ->
  Sail._get_Mstatus_VS word = Z_to_bv 2 0.
Proof.
  intro Hfixed. unfold Sail._get_Mstatus_VS, subrange_vec_dec.
  rewrite autocast_refl. unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
  change (bv_extract 9 2 word = Z_to_bv 2 0).
  apply status_extract_pair_zero; apply Hfixed;
    cbn [mstatus_configured_fixed_indices In]; repeat first [left; reflexivity | right].
Qed.

Local Lemma configured_mstatus_get_xs_zero word :
  mstatus_configured_fixed_fields word ->
  Sail._get_Mstatus_XS word = Z_to_bv 2 0.
Proof.
  intro Hfixed. unfold Sail._get_Mstatus_XS, subrange_vec_dec.
  rewrite autocast_refl. unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
  change (bv_extract 15 2 word = Z_to_bv 2 0).
  apply status_extract_pair_zero; apply Hfixed;
    cbn [mstatus_configured_fixed_indices In]; repeat first [left; reflexivity | right].
Qed.

Local Lemma configured_status_dirty_test (value : bv 2) :
  Instances.generic_eq (Sail.extStatus_map_backwards value) ST.Dirty =
  bool_decide (bv_unsigned value = 3).
Proof.
  pose proof (bv_unsigned_in_range 2 value) as Hrange.
  change (0 <= bv_unsigned value < 4) in Hrange.
  assert (Hcases : bv_unsigned value = 0 \/ bv_unsigned value = 1 \/
    bv_unsigned value = 2 \/ bv_unsigned value = 3) by lia.
  destruct Hcases as [Hvalue | [Hvalue | [Hvalue | Hvalue]]].
  all: let bits := match type of Hvalue with _ = ?bits => constr:(bits) end in
    replace value with (Z_to_bv 2 bits) by (rewrite <- Hvalue; apply Z_to_bv_bv_unsigned).
  all: vm_compute; reflexivity.
Qed.

Theorem sail_configured_mstatus_result_syncs_prefix old value (mpp : bv 2) :
  mstatus_configured_fixed_fields old ->
  scalar_configured_mstatus_result old value mpp =
  mstatus_sync_sd (scalar_configured_mstatus_prefix old value mpp).
Proof.
  intro Hold. unfold scalar_configured_mstatus_result. cbn zeta.
  set (updated := scalar_configured_mstatus_prefix old value mpp).
  assert (Hfixed : mstatus_configured_fixed_fields updated).
  { unfold updated. rewrite sail_configured_mstatus_prefix_agrees by exact Hold.
    now apply source_mstatus_written_fields_preserve_profile. }
  rewrite (configured_mstatus_get_xs_zero _ Hfixed), (configured_mstatus_get_vs_zero _ Hfixed).
  replace (Instances.generic_eq (Sail.extStatus_map_backwards (Z_to_bv 2 0)) ST.Dirty)
    with false by reflexivity.
  rewrite !orb_false_r.
  assert (Hfs : Sail._get_Mstatus_FS updated = bv_extract 13 2 updated).
  { unfold Sail._get_Mstatus_FS, subrange_vec_dec.
    rewrite autocast_refl. unfold to_word_idx. rewrite MachineWord.cast_idx_refl. reflexivity. }
  rewrite Hfs, configured_status_dirty_test.
  unfold mstatus_sync_sd, mstatus_SD_bit. cbn zeta.
  set (dirty := bool_decide (bv_unsigned (bv_extract 13 2 updated) = 3)).
  unfold Sail._update_Mstatus_SD, update_subrange_vec_dec.
  rewrite autocast_refl. unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
  change (MachineWord.update_slice updated 63%N (Sail.bool_to_bit dirty) =
    bv_set_bit updated 63%N dirty).
  transitivity (bv_set_bit updated 63%N (eq_vec (Sail.bool_to_bit dirty) ('b"1"))).
  - exact (update_slice_1_eq_bv_set_bit updated 63%N _ ltac:(lia)).
  - destruct dirty; reflexivity.
Qed.

Theorem sail_configured_mstatus_result_agrees old value :
  mstatus_configured_fixed_fields old ->
  scalar_configured_mstatus_result old value (scalar_configured_mstatus_mpp value) =
  legalize_mstatus old value.
Proof.
  intro Hold. rewrite sail_configured_mstatus_result_syncs_prefix by exact Hold.
  symmetry. now apply source_mstatus_legalize_syncs_configured_prefix.
Qed.
