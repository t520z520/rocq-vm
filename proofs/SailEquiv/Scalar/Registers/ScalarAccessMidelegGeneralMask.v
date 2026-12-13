(** * Generalized masked Sail result for mideleg writes *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import list decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun CsrEquiv_PlainRw CsrEquiv_TrapCsrs.

Import ListNotations.
Open Scope Z_scope.

(** The generated platform permits only 0x2222 in mideleg.  legalize_mideleg
    then gates SSCOFPMF's LCOFI bit and the three S interrupt bits.  With
    SSCOFPMF disabled and S enabled, its remaining value is value & 0x222. *)
Local Definition mideleg_normalize_bits (original : word64) : word64 :=
  Sail._update_Minterrupts_SGEI
    (Sail._update_Minterrupts_VSSI
      (Sail._update_Minterrupts_VSTI
        (Sail._update_Minterrupts_VSEI
          (Sail._update_Minterrupts_SSI
            (Sail._update_Minterrupts_STI
              (Sail._update_Minterrupts_SEI
                (Sail._update_Minterrupts_LCOFI original ('b"0"))
                (Sail._get_Minterrupts_SEI original))
              (Sail._get_Minterrupts_STI original))
            (Sail._get_Minterrupts_SSI original))
          ('b"0"))
        ('b"0"))
      ('b"0"))
    ('b"0").

Local Definition mideleg_platform_mask : word64 := Z_to_bv 64 0x2222.
Local Definition mideleg_enabled_mask : word64 := Z_to_bv 64 0x222.

Local Definition mideleg_normalization_certificate n :=
  let word := Z_to_bv 64 n in
  bool_decide (mideleg_normalize_bits (bv_and word mideleg_platform_mask) =
    bv_and word mideleg_enabled_mask).

Local Lemma mideleg_normalization_certificate_checked :
  forallb mideleg_normalization_certificate (seqZ 0 16384) = true.
Proof. vm_compute. reflexivity. Qed.

Local Lemma mideleg_normalized_word value :
    mideleg_normalize_bits (bv_and value mideleg_platform_mask) =
    bv_and value mideleg_enabled_mask.
Proof.
  set (masked := bv_and value mideleg_platform_mask).
  assert (Hbound : 0 <= bv_unsigned masked < 16384).
  { unfold masked. rewrite bv_and_unsigned.
    change (0 <= Z.land (bv_unsigned value) 8738 < 16384).
    pose proof (bv_unsigned_in_range 64 value) as Hvalue.
    assert (Hnonneg : 0 <= Z.land (bv_unsigned value) 8738).
    { apply Z.land_nonneg. right. lia. }
    split; [exact Hnonneg|].
    destruct (Z.eq_dec (Z.land (bv_unsigned value) 8738) 0) as [-> | Hnz];
      [lia|].
    change (Z.land (bv_unsigned value) 8738 < 2 ^ 14).
    apply (proj2 (Z.log2_lt_pow2 (Z.land (bv_unsigned value) 8738) 14 ltac:(lia))).
    pose proof (Z.log2_land (bv_unsigned value) 8738 ltac:(lia) ltac:(lia)) as Hlog.
    pose proof (Z.le_min_r (Z.log2 (bv_unsigned value)) (Z.log2 8738)).
    change (Z.log2 8738) with 13 in *.
    lia. }
  assert (Hin : In (bv_unsigned masked) (seqZ 0 16384)).
  { rewrite <- list_elem_of_In, elem_of_seqZ. exact Hbound. }
  pose proof (proj1 (forallb_forall _ _) mideleg_normalization_certificate_checked
    (bv_unsigned masked) Hin) as Hchecked.
  unfold mideleg_normalization_certificate in Hchecked.
  rewrite Z_to_bv_bv_unsigned in Hchecked.
  apply bool_decide_eq_true in Hchecked.
  assert (Hwide : bv_and masked mideleg_platform_mask = masked).
  { apply bv_eq. unfold masked. rewrite !bv_and_unsigned, <- Z.land_assoc, Z.land_diag.
    reflexivity. }
  assert (Hnarrow : bv_and masked mideleg_enabled_mask = bv_and value mideleg_enabled_mask).
  { apply bv_eq. unfold masked. rewrite !bv_and_unsigned, <- Z.land_assoc.
    reflexivity. }
  now rewrite Hwide, Hnarrow in Hchecked.
Qed.

Theorem sail_legalize_mideleg_result_masked_0x222 fallback s old_value value :
  (exists trace, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s trace) ->
  exists trace, sail_run (with_registers fallback)
    (Sail.legalize_mideleg old_value value) s
    (bv_and value (Z_to_bv 64 0x222)) s trace.
Proof.
  intros (s_trace & HS).
  assert (Hcof : Sail.currentlyEnabled ST.Ext_Sscofpmf = ST.returnM false)
    by (vm_compute; reflexivity).
  assert (Hhypervisor : Sail.currentlyEnabled ST.Ext_H = ST.returnM false)
    by (vm_compute; reflexivity).
  unfold Sail.legalize_mideleg.
  rewrite Hcof, !Hhypervisor.
  rewrite bind_returnM_m. cbn beta iota zeta.
  exists (s_trace ++ s_trace ++ s_trace ++ [])%list.
  do 3 (eapply sail_run_bind; [exact HS |]; cbn beta iota zeta).
  repeat rewrite bind_returnM_m. cbn beta iota zeta.
  assert (Hinitial : Sail.Mk_Minterrupts
    (or_vec (and_vec value Sail.plat_mideleg_delegatable_bits)
      Sail.plat_mideleg_read_only_one_bits) = bv_and value mideleg_platform_mask).
  { assert (Hplatform : Sail.plat_mideleg_delegatable_bits = mideleg_platform_mask)
      by (apply bv_eq; vm_compute; reflexivity).
    assert (Hreadonly : Sail.plat_mideleg_read_only_one_bits = Z_to_bv 64 0)
      by (apply bv_eq; vm_compute; reflexivity).
    rewrite Hplatform, Hreadonly.
    apply bv_eq.
    change (bv_unsigned (bv_or (bv_and value mideleg_platform_mask) (Z_to_bv 64 0)) =
      bv_unsigned (bv_and value mideleg_platform_mask)).
    rewrite bv_or_unsigned. apply Z.lor_0_r. }
  change (sail_run (with_registers fallback)
    (ST.returnM (mideleg_normalize_bits (Sail.Mk_Minterrupts
      (or_vec (and_vec value Sail.plat_mideleg_delegatable_bits)
        Sail.plat_mideleg_read_only_one_bits)))) s
    (bv_and value mideleg_enabled_mask) s []).
  rewrite Hinitial, mideleg_normalized_word. constructor.
Qed.

Theorem sail_write_mideleg_result_masked_0x222 fallback s value :
  (exists trace, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s trace) ->
  exists trace, sail_run (with_registers fallback)
    (Sail.write_CSR trap_mideleg_addr value) s
    (@Values.Ok word64 unit (bv_and value (Z_to_bv 64 0x222)))
    (ST.register_set trap_mideleg_reg (bv_and value (Z_to_bv 64 0x222)) s) trace.
Proof.
  intros HS.
  apply sail_write_mideleg_exact.
  exact (sail_legalize_mideleg_result_masked_0x222 fallback s
    (ST.register_lookup trap_mideleg_reg s) value HS).
Qed.

(** The existing concrete witness is the value 0x2000.  Since 0x2000 has
    only the LCOFI bit, the generalized S mask removes it when Sscofpmf is
    disabled, while the handwritten source mask 0x2222 retains it. *)

Theorem mideleg_masks_agree_iff_overflow_clear (value : word64) :
  bv_and value (Z_to_bv 64 0x2222) = bv_and value (Z_to_bv 64 0x222) <->
  bv_bit value 13 = false.
Proof.
  unfold bv_bit. split.
  - intro Hequal.
    apply (f_equal (@bv_unsigned 64)) in Hequal.
    rewrite !bv_and_unsigned in Hequal.
    apply (f_equal (fun n => Z.testbit n 13)) in Hequal.
    rewrite !Z.land_spec in Hequal.
    change ((Z.testbit (bv_unsigned value) 13 && true)%bool =
      (Z.testbit (bv_unsigned value) 13 && false)%bool) in Hequal.
    now rewrite Bool.andb_true_r, Bool.andb_false_r in Hequal.
  - intro Hoverflow. apply bv_eq. rewrite !bv_and_unsigned.
    change (Z.land (bv_unsigned value) 0x2222 =
      Z.land (bv_unsigned value) (Z.clearbit 0x2222 13)).
    apply Z.bits_inj. intro bit.
    rewrite !Z.land_spec, Z.clearbit_eqb.
    destruct (Z.eqb 13 bit) eqn:Hbit.
    + apply Z.eqb_eq in Hbit. subst bit. change (Z.testbit (bv_unsigned value) 13 = false) in Hoverflow. now rewrite Hoverflow.
    + cbn. now rewrite Bool.andb_true_r.
Qed.

Theorem source_and_sail_mideleg_write_agree_without_overflow fallback cs s value :
  bv_bit value 13 = false ->
  (exists trace, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s trace) ->
  exists cs' trace,
    csr_write cs PrivM trap_mideleg_addr value = Some cs' /\
    sail_run (with_registers fallback) (Sail.write_CSR trap_mideleg_addr value) s
      (@Values.Ok word64 unit (csr_mideleg cs'))
      (ST.register_set trap_mideleg_reg (csr_mideleg cs') s) trace.
Proof.
  intros Hoverflow Hsupervisor.
  assert (Hsource : exists cs',
    csr_write cs PrivM trap_mideleg_addr value = Some cs' /\
    csr_mideleg cs' = bv_and value (Z_to_bv 64 0x2222)).
  { eexists. split; reflexivity. }
  destruct Hsource as (cs' & Hsource & Hvalue).
  destruct (sail_write_mideleg_result_masked_0x222 fallback s value Hsupervisor)
    as (trace & Hsail).
  exists cs', trace. split; [exact Hsource|].
  rewrite Hvalue, (proj2 (mideleg_masks_agree_iff_overflow_clear value) Hoverflow).
  exact Hsail.
Qed.
