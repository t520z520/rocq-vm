(** * The generated SIG reserved-bit guard agrees with the source mask *)
From Stdlib Require Import ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import SailInterruptGenerator.
From RocqVMProofs.SailEquiv Require Import SailBridge
  PrivEquiv_MretSret IrqEquivMtiComposition Sv39EquivValidityRun.

Open Scope Z_scope.

Definition scalar_sig_platform_clear_enables (data : word64) : word64 :=
  Sail._update_Minterrupts_SSI
    (Sail._update_Minterrupts_MSI
      (Sail._update_Minterrupts_SEI
        (Sail._update_Minterrupts_MEI data (Z_to_bv 1 0)) (Z_to_bv 1 0)) (Z_to_bv 1 0)) (Z_to_bv 1 0).

Local Lemma scalar_sig_enable_bit j :
  (j < 31)%N ->
  Z.testbit 0xA0A (Z.of_N j) =
    ((j =? 1)%N || (j =? 3)%N || (j =? 9)%N || (j =? 11)%N)%bool.
Proof.
  intro Hj.
  remember (N.to_nat j) as k eqn:Hk.
  assert (Hfin : (k < 31)%nat) by lia.
  assert (Hnumeric : j = N.of_nat k).
  { apply N2Nat.inj. now rewrite Nat2N.id, Hk. }
  clear Hk Hj.
  subst j.
  do 31 (destruct k as [|k]; [reflexivity|]).
  lia.
Qed.

Local Lemma scalar_sig_clear_one (data : word64) lo j :
  (lo < 64)%N -> (j < 64)%N ->
  bv_bit (bv_set_field data lo (Z_to_bv 1 0)) j =
  if (j =? lo)%N then false else bv_bit data j.
Proof.
  intros Hlo Hj. rewrite bv_bit_bv_set_field by lia.
  destruct (N.eqb_spec j lo) as [-> | Hne].
  - rewrite N.leb_refl, (proj2 (N.ltb_lt lo (lo+1)) ltac:(lia)), N.sub_diag.
    reflexivity.
  - destruct (N.leb_spec lo j); destruct (N.ltb_spec j (lo+1)); try reflexivity. lia.
Qed.

Lemma scalar_sig_platform_clear_enables_bit data j :
  (j < 31)%N ->
  bv_bit (scalar_sig_platform_clear_enables data) j =
  (bv_bit data j && negb (Z.testbit 0xA0A (Z.of_N j)))%bool.
Proof.
  intro Hj.
  unfold scalar_sig_platform_clear_enables, Sail._update_Minterrupts_SSI,
    Sail._update_Minterrupts_MSI, Sail._update_Minterrupts_SEI, Sail._update_Minterrupts_MEI,
    update_subrange_vec_dec.
  rewrite !autocast_refl. unfold to_word_idx. rewrite !MachineWord.cast_idx_refl.
  change (bv_bit (MachineWord.update_slice
    (MachineWord.update_slice (MachineWord.update_slice
      (MachineWord.update_slice data 11%N (Z_to_bv 1 0)) 9%N (Z_to_bv 1 0)) 3%N (Z_to_bv 1 0))
    1%N (Z_to_bv 1 0)) j =
    (bv_bit data j && negb (Z.testbit 0xA0A (Z.of_N j)))%bool).
  rewrite !update_slice_eq_bv_set_field, !scalar_sig_clear_one by lia.
  rewrite scalar_sig_enable_bit by exact Hj.
  destruct (j =? 1)%N, (j =? 3)%N, (j =? 9)%N, (j =? 11)%N;
    cbn [orb negb]; now rewrite ?andb_false_r, ?andb_true_r.
Qed.

Theorem scalar_sig_platform_reserved_mask_agrees (data : word64) :
  bv_unsigned (bv_extract 0 31 (scalar_sig_platform_clear_enables data)) =
  Z.land (bv_unsigned (bv_extract 0 31 data)) (Z.lnot 0xA0A).
Proof.
  apply Z.bits_inj_iff'. intros i Hi.
  rewrite Z.land_spec, Z.lnot_spec by exact Hi.
  destruct (Z_lt_ge_dec i 31) as [Hlo | Hhi].
  - rewrite <- (Z2N.id i Hi).
    change (bv_bit (bv_extract 0 31 (scalar_sig_platform_clear_enables data)) (Z.to_N i) =
      (bv_bit (bv_extract 0 31 data) (Z.to_N i) &&
        negb (Z.testbit 0xA0A (Z.of_N (Z.to_N i))))%bool).
    rewrite !bv_bit_extract_gen by lia.
    rewrite ?N.add_0_l. apply scalar_sig_platform_clear_enables_bit. lia.
  - assert (Hupper : forall v : bv 31, Z.testbit (bv_unsigned v) i = false).
    { intro v. destruct (bv_unsigned_in_range 31 v) as [Hv Hbound].
      exact ((proj1 (Z.bounded_iff_bits_nonneg 31 _ ltac:(lia) Hv)) Hbound i ltac:(lia)). }
    now rewrite !Hupper.
Qed.

Corollary scalar_sig_platform_reserved_mask_rejects (data : word64) :
  @neq_vec 31 (bv_extract 0 31 (scalar_sig_platform_clear_enables data)) (Z_to_bv 31 0) = true <->
  Z.land (bv_unsigned (bv_extract 0 31 data)) (Z.lnot 0xA0A) <> 0.
Proof.
  assert (Hzero : Sail.zeros' 31 = Z_to_bv 31 0) by (apply bv_eq; reflexivity).
  now rewrite <- Hzero, Sv39EquivValidityRun.neq_vec_zero_iff,
    scalar_sig_platform_reserved_mask_agrees.
Qed.
