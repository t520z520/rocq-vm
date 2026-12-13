(** * Generated Sail PMA check for ordinary scalar loads and stores *)
From Stdlib Require Import ZArith Bool Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts.
From RocqVM.Base Require Import Types Platform.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn SailBareTranslate.

Open Scope Z_scope.

Local Lemma pma_uint64 (a : paddr) : @uint 64 a = bv_unsigned a.
Proof.
  change (Z.of_N (Z.to_N (bv_unsigned a)) = bv_unsigned a).
  apply Z2N.id, bv_unsigned_in_range.
Qed.

Local Lemma pma_sub_mod64_neg d :
  -(2 ^ 64) <= d < 0 -> bv_wrap 64 d = d + 2 ^ 64.
Proof.
  intros Hd.
  unfold bv_wrap. change (d mod (2 ^ 64) = d + 2 ^ 64).
  replace (d + 2 ^ 64) with (d + 1 * 2 ^ 64) by ring.
  rewrite <- (Z.mod_add d 1 (2 ^ 64)) at 1 by lia.
  apply Z.mod_small. lia.
Qed.

Lemma sail_pma_region_match_width (pa : paddr) region sail_region width :
  ST.PMA_Region_base sail_region = pma_base region ->
  bv_unsigned (ST.PMA_Region_size sail_region) = pma_size region ->
  bv_unsigned (pma_base region) + pma_size region < 2 ^ 64 ->
  0 <= width ->
  bv_unsigned pa + width < 2 ^ 64 ->
  @Sail.range_subset 64 pa (Z_to_bv 64 width)
    (ST.PMA_Region_base sail_region) (ST.PMA_Region_size sail_region) =
  pma_region_contains region pa width.
Proof.
  intros Hbase Hsize Hregion Hwidth Haddr.
  rewrite Hbase.
  unfold Sail.range_subset, Sail.zopz0zIzJ_u, pma_region_contains.
  rewrite !pma_uint64.
  unfold Operators_mwords.add_vec, Operators_mwords.sub_vec,
    Operators_mwords.word_binop, MachineWord.add, MachineWord.sub.
  rewrite !bv_sub_unsigned, !bv_add_unsigned.
  lazymatch goal with
  | |- context [@bv_unsigned ?n (ST.PMA_Region_size sail_region)] =>
    let Hsize_at_width := fresh in
    assert (Hsize_at_width : @bv_unsigned n (ST.PMA_Region_size sail_region) =
      pma_size region) by exact Hsize;
    rewrite Hsize_at_width
  end.
  pose proof (bv_unsigned_in_range 64 pa) as Ha.
  pose proof (bv_unsigned_in_range 64 (pma_base region)) as Hb.
  pose proof (bv_unsigned_in_range 64 (ST.PMA_Region_size sail_region)) as Hs.
  change (@bv_unsigned 64%N (ST.PMA_Region_size sail_region) = pma_size region) in Hsize.
  rewrite Hsize in Hs.
  change (bv_modulus 64) with (2 ^ 64) in Ha, Hb, Hs.
  rewrite (Z_to_bv_small 64 width) by (change (bv_modulus 64) with (2 ^ 64); lia).
  rewrite (bv_wrap_small 64 (bv_unsigned pa + width)) by (change (bv_modulus 64) with (2 ^ 64); lia).
  rewrite (bv_wrap_small 64 (bv_unsigned (pma_base region) + pma_size region))
    by (change (bv_modulus 64) with (2 ^ 64); lia).
  replace (bv_unsigned (pma_base region) + pma_size region - bv_unsigned (pma_base region))
    with (pma_size region) by lia.
  rewrite (bv_wrap_small 64 (pma_size region)) by exact Hs.
  apply Bool.eq_true_iff_eq.
  rewrite !andb_true_iff, !Z.leb_le, bool_decide_eq_true.
  destruct (Z_le_gt_dec (bv_unsigned (pma_base region)) (bv_unsigned pa)) as [Hle | Hgt].
  - repeat rewrite bv_wrap_small by (change (bv_modulus 64) with (2 ^ 64); lia).
    lia.
  - rewrite pma_sub_mod64_neg by lia. lia.
Qed.


Local Lemma scalar_pma_bind_return {A B} (a : A) (k : A -> ST.M B) :
  ST.Defs.bind (ST.returnM a) k = k a.
Proof. reflexivity. Qed.

(** With a zero scalar atomicity-granule exponent, generated Sail does not
    grant misaligned atomicity.  When the PMA has no scalar load/store
    misalignment exception, the fallback result is CanSplit at exponent zero.
    Aligned accesses retain the generated CannotSplit result. *)
Theorem sail_mag_pma_check_scalar_data pma access (pa : paddr) width :
  (access = ST.Load ST.Data \/ access = ST.Store ST.Data) ->
  0 < width <= 8 ->
  ST.PMA_misaligned_atomicity_granule_size_exp pma = 0 ->
  ST.PMAMisalignedExceptions_load_store
    (ST.PMA_misaligned_exceptions pma) = None ->
  Sail.mag_pma_check pma access (ST.Physaddr pa) width =
    ST.returnM (Values.Ok
      (if Sail.is_aligned_paddr (ST.Physaddr pa) width
       then (ST.CannotSplit, 0) else (ST.CanSplit, 0))).
Proof.
  intros Haccess Hwidth Hgran Hexception.
  assert (Hle : (width <=? Sail.xlen_bytes) = true).
  { apply Z.leb_le. change (width <= 8). lia. }
  assert (Happlicable : Sail.is_mag_applicable_access access width = ST.returnM true).
  { destruct Haccess as [-> | ->]; cbn [Sail.is_mag_applicable_access];
      rewrite Hle; reflexivity. }
  assert (Hvector : Sail.is_vector_access access = false).
  { destruct Haccess as [-> | ->]; reflexivity. }
  assert (Hmag : Sail.mag_of_pma pma false = None).
  { unfold Sail.mag_of_pma. now rewrite Hgran. }
  assert (Hwithin :
    Sail.within_pma_mag pma (ST.Physaddr pa) width (Sail.is_vector_access access) = false).
  { unfold Sail.within_pma_mag. now rewrite Hvector, Hmag. }
  unfold Sail.mag_pma_check.
  rewrite Happlicable, scalar_pma_bind_return, Hwithin.
  cbn [andb]. rewrite orb_false_r.
  destruct (Sail.is_aligned_paddr (ST.Physaddr pa) width); [reflexivity |].
  assert (Hexc : Sail.pma_misaligned_exception pma access = ST.returnM None).
  { destruct Haccess as [-> | ->]; cbn [Sail.pma_misaligned_exception];
      now rewrite Hexception. }
  rewrite Hexc, scalar_pma_bind_return, Hvector, Hmag. reflexivity.
Qed.

Local Lemma scalar_pma_assert_true msg :
  ST.Defs.assert_exp' (E := ST.exception) true msg = ST.returnM eq_refl.
Proof. reflexivity. Qed.

Theorem sail_scalar_pma_check_selected s (store : bool) (pa : paddr) width region :
  let addr := ST.Physaddr pa in
  let attrs := ST.PMA_Region_attributes region in
  let access := if store then ST.Store ST.Data else ST.Load ST.Data in
  let permission := if store then ST.PMA_writable attrs else ST.PMA_readable attrs in
  let fault := if store then ST.E_SAMO_Access_Fault tt else ST.E_Load_Access_Fault tt in
  let split := if Sail.is_aligned_paddr addr width then ST.CannotSplit else ST.CanSplit in
  Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s) addr width = Some region ->
  0 < width <= 8 ->
  ST.PMA_misaligned_atomicity_granule_size_exp attrs = 0 ->
  ST.PMAMisalignedExceptions_load_store (ST.PMA_misaligned_exceptions attrs) = None ->
  exists trace,
    sail_run (with_registers reject_effects)
      (Sail.pmaCheck addr width access ST.PBMT_PMA false) s
      (if permission then Values.Ok (ST.Build_Phys_Mem_Access_Info split 0)
       else Values.Err fault) s trace.
Proof.
  destruct region as [rbase rsize rattrs rdt].
  intros addr attrs access permission fault spl Hselected Hwidth Hgran Hexception.
  assert (Haccess : access = ST.Load ST.Data \/ access = ST.Store ST.Data)
    by (unfold access; destruct store; auto).
  pose proof (sail_mag_pma_check_scalar_data attrs access pa width Haccess Hwidth
    Hgran Hexception) as Hmag.
  unfold Sail.pmaCheck. eexists. eapply run_lift_then_catch.
  - intros. reflexivity.
  - econstructor; [reflexivity | constructor].
  - rewrite Hselected. cbn beta iota zeta.
    rewrite mr_bind_return. cbn [Sail.override_PMA].
    unfold addr, attrs, access, permission, fault, spl in *.
    cbn [ST.PMA_Region_attributes] in *.
    destruct store; cbn beta iota zeta in *;
      rewrite scalar_pma_assert_true, mr_lift_return, mr_bind_return.
    + destruct (ST.PMA_writable rattrs) eqn:Hpermission;
        unfold addr, attrs; cbn [ST.PMA_Region_attributes];
        rewrite ?Hpermission, mr_bind_return; cbn [ST.not].
      * rewrite Hmag, mr_lift_return, mr_bind_return.
        destruct (Sail.is_aligned_paddr (ST.Physaddr pa) width); constructor.
      * constructor.
    + destruct (ST.PMA_readable rattrs) eqn:Hpermission;
        unfold addr, attrs; cbn [ST.PMA_Region_attributes];
        rewrite ?Hpermission, mr_bind_return; cbn [ST.not].
      * rewrite Hmag, mr_lift_return, mr_bind_return.
        destruct (Sail.is_aligned_paddr (ST.Physaddr pa) width); constructor.
      * constructor.
Qed.

Record R_scalar_pma_attributes (attrs : PMAAttributes) (sail_attrs : ST.PMA) : Prop := {
  scalar_pma_readable : ST.PMA_readable sail_attrs = pma_readable attrs;
  scalar_pma_writable : ST.PMA_writable sail_attrs = pma_writable attrs;
  scalar_pma_granule_zero : ST.PMA_misaligned_atomicity_granule_size_exp sail_attrs = 0;
  scalar_pma_no_alignment_exception :
    ST.PMAMisalignedExceptions_load_store (ST.PMA_misaligned_exceptions sail_attrs) = None
}.

Record R_scalar_pma_region (region : PMARegion) (sail_region : ST.PMA_Region) : Prop := {
  scalar_pma_base : ST.PMA_Region_base sail_region = pma_base region;
  scalar_pma_size : bv_unsigned (ST.PMA_Region_size sail_region) = pma_size region;
  scalar_pma_nonwrapping : bv_unsigned (pma_base region) + pma_size region < 2 ^ 64;
  scalar_pma_attributes :
    R_scalar_pma_attributes (pma_attrs region) (ST.PMA_Region_attributes sail_region)
}.

Local Lemma scalar_pma_subrange64 (x : word64) :
  @subrange_vec_dec 64 x 63 0 = x.
Proof.
  unfold subrange_vec_dec, to_word_idx.
  rewrite autocast_refl, MachineWord.cast_idx_refl.
  apply bv_eq.
  unfold MachineWord.slice.
  cbn [MachineWord.Z_idx].
  rewrite bv_extract_unsigned, Z.shiftr_0_r, bv_wrap_bv_unsigned.
  reflexivity.
Qed.

Local Lemma scalar_pma_to_bits64 (z : Z) (Hz : 0 <= z < 2 ^ 64) :
  Sail.to_bits 64 z = Z_to_bv 64 z.
Proof.
  unfold Sail.to_bits, get_slice_int.
  destruct z as [|p|p]; unfold get_slice_int'; cbn.
  - change (@mword_of_int 64 0) with (Z_to_bv 64 0).
    rewrite scalar_pma_subrange64, autocast_refl.
    reflexivity.
  - change (@mword_of_int 64 (Z.pos p)) with (Z_to_bv 64 (Z.pos p)).
    rewrite scalar_pma_subrange64, autocast_refl.
    reflexivity.
  - exfalso. lia.
Qed.


Theorem sail_scalar_pma_lookup_agrees regions sail_regions (pa : paddr) width :
  Forall2 R_scalar_pma_region regions sail_regions ->
  0 <= width ->
  bv_unsigned pa + width < 2 ^ 64 ->
  match lookup_pma regions pa width,
        Sail.matching_pma_region sail_regions (ST.Physaddr pa) width with
  | Some attrs, Some selected =>
      R_scalar_pma_attributes attrs (ST.PMA_Region_attributes selected)
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros Hregions Hwidth Haddr.
  unfold Sail.matching_pma_region. cbn [Sail.bits_of_physaddr].
  rewrite SailBareTranslate.zero_extend_64_id.
  rewrite scalar_pma_to_bits64 by (pose proof (bv_unsigned_in_range 64 pa); lia).
  induction Hregions as [|region selected regions sail_regions Hregion Hregions IH].
  - exact I.
  - destruct Hregion as [Hbase Hsize Hwrap Hattrs].
    cbn [lookup_pma Sail.matching_pma_region_bits_range].
    rewrite (sail_pma_region_match_width pa region selected width
      Hbase Hsize Hwrap Hwidth Haddr).
    destruct (pma_region_contains region pa width); assumption.
Qed.

Theorem sail_scalar_pma_check_matches_source (cfg : PlatformConfig) s
    (store : bool) (pa : paddr) width :
  let sail_regions := ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s in
  let addr := ST.Physaddr pa in
  let access := if store then ST.Store ST.Data else ST.Load ST.Data in
  let acc := if store then AccStore else AccLoad in
  let fault := if store then ST.E_SAMO_Access_Fault tt else ST.E_Load_Access_Fault tt in
  let split := if Sail.is_aligned_paddr addr width then ST.CannotSplit else ST.CanSplit in
  Forall2 R_scalar_pma_region (cfg_regions cfg) sail_regions ->
  0 < width <= 8 ->
  bv_unsigned pa + width < 2 ^ 64 ->
  paddr_valid pa = true ->
  exists trace,
    sail_run (with_registers reject_effects)
      (Sail.pmaCheck addr width access ST.PBMT_PMA false) s
      (match pma_check_range cfg pa width acc false false with
       | Some _ => Values.Ok (ST.Build_Phys_Mem_Access_Info split 0)
       | None => Values.Err fault
       end) s trace.
Proof.
  intros sail_regions addr access acc fault split Hregions Hwidth Hnonwrap Hvalid.
  pose proof (sail_scalar_pma_lookup_agrees (cfg_regions cfg) sail_regions pa width
    Hregions ltac:(lia) Hnonwrap) as Hlookup.
  unfold pma_check_range. rewrite Hvalid.
  fold sail_regions addr in Hlookup.
  destruct (lookup_pma (cfg_regions cfg) pa width) as [attrs|] eqn:Hattrs;
    destruct (Sail.matching_pma_region sail_regions addr width) as [region|] eqn:Hselected;
    try contradiction.
  - destruct Hlookup as [Hread Hwrite Hgran Hexception].
    pose proof (sail_scalar_pma_check_selected s store pa width region Hselected
      Hwidth Hgran Hexception) as Hrun.
    destruct store; cbv zeta in *; rewrite ?Hread, ?Hwrite in Hrun;
      destruct (pma_readable attrs), (pma_writable attrs); exact Hrun.
  - unfold Sail.pmaCheck.
    eexists. eapply run_lift_then_catch;
      [intros; reflexivity | econstructor; [reflexivity | constructor] |].
    fold sail_regions addr. rewrite Hselected.
    destruct store; constructor.
Qed.
