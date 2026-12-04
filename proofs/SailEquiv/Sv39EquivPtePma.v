From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailBareTranslate PmpEquivTorRun Sv39EquivPteRead Sv39EquivWalkRun.

Import ListNotations Sv39EquivPteRead Sv39EquivWalkRun.
Open Scope Z_scope.

(** Both models search in list order and require the complete W8 access
    to lie in the selected region. Sail's PTE-specific bit corresponds to
    RocqVM's conjunction of PTE access and ordinary readability. *)
Record R_pte_pma_region (region : PMARegion) (sail_region : ST.PMA_Region) : Prop := {
  pte_pma_base_eq : ST.PMA_Region_base sail_region = pma_base region;
  pte_pma_size_eq : bv_unsigned (ST.PMA_Region_size sail_region) = pma_size region;
  pte_pma_region_nonwrapping : bv_unsigned (pma_base region) + pma_size region < 2 ^ 64;
  pte_pma_permission_eq : ST.PMA_supports_pte_read (ST.PMA_Region_attributes sail_region) =
    (pma_pte_read (pma_attrs region) && pma_readable (pma_attrs region))%bool
}.

Definition R_pte_pma_regions (cfg : PlatformConfig) (s : ST.regstate) : Prop :=
  Forall2 R_pte_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s).

Local Lemma pte_pma_sub_mod64_neg d :
  -(2 ^ 64) <= d < 0 -> bv_wrap 64 d = d + 2 ^ 64.
Proof.
  intros Hd.
  unfold bv_wrap. change (d mod (2 ^ 64) = d + 2 ^ 64).
  replace (d + 2 ^ 64) with (d + 1 * 2 ^ 64) by ring.
  rewrite <- (Z.mod_add d 1 (2 ^ 64)) at 1 by lia.
  apply Z.mod_small. lia.
Qed.

Lemma sail_pte_pma_region_match (pa : paddr) region sail_region :
  R_pte_pma_region region sail_region ->
  bv_unsigned pa + 8 < 2 ^ 64 ->
  @Sail.range_subset 64 pa (Z_to_bv 64 8)
    (ST.PMA_Region_base sail_region) (ST.PMA_Region_size sail_region) =
  pma_region_contains region pa 8.
Proof.
  intros [Hbase Hsize Hregion _] Haddr.
  rewrite Hbase.
  unfold Sail.range_subset, Sail.zopz0zIzJ_u, pma_region_contains.
  rewrite !uint_bv_unsigned64.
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
  change (bv_unsigned (Z_to_bv 64 8)) with 8.
  pose proof (bv_unsigned_in_range 64 pa) as Ha.
  pose proof (bv_unsigned_in_range 64 (pma_base region)) as Hb.
  pose proof (bv_unsigned_in_range 64 (ST.PMA_Region_size sail_region)) as Hs.
  change (@bv_unsigned 64%N (ST.PMA_Region_size sail_region) = pma_size region) in Hsize.
  rewrite Hsize in Hs.
  change (bv_modulus 64) with (2 ^ 64) in Ha, Hb, Hs.
  rewrite (bv_wrap_small 64 (bv_unsigned pa + 8)) by (change (bv_modulus 64) with (2 ^ 64); lia).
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
  - rewrite pte_pma_sub_mod64_neg by lia. lia.
Qed.

Definition sail_pte_pma_permission (region : option ST.PMA_Region) : bool :=
  match region with
  | Some r => ST.PMA_supports_pte_read (ST.PMA_Region_attributes r)
  | None => false
  end.

Theorem sail_pte_pma_lookup_agrees regions sail_regions (pa : paddr) :
  Forall2 R_pte_pma_region regions sail_regions ->
  bv_unsigned pa + 8 < 2 ^ 64 ->
  sail_pte_pma_permission (Sail.matching_pma_region sail_regions (ST.Physaddr pa) 8) =
  match lookup_pma regions pa 8 with
  | Some attrs => (pma_pte_read attrs && pma_readable attrs)%bool
  | None => false
  end.
Proof.
  intros Hregions Haddr.
  unfold Sail.matching_pma_region. cbn [Sail.bits_of_physaddr].
  rewrite SailBareTranslate.zero_extend_64_id.
  change (Sail.to_bits 64 8) with (Z_to_bv 64 8).
  induction Hregions as [|region sail_region regions sail_regions Hregion Hregions IH].
  - reflexivity.
  - cbn [Sail.matching_pma_region_bits_range lookup_pma].
    rewrite (sail_pte_pma_region_match pa region sail_region Hregion Haddr).
    destruct (pma_region_contains region pa 8).
    + exact (pte_pma_permission_eq _ _ Hregion).
    + exact IH.
Qed.

Definition sail_pte_access_info : ST.Phys_Mem_Access_Info :=
  {| ST.Phys_Mem_Access_Info_splittable := ST.CannotSplit;
     ST.Phys_Mem_Access_Info_granule_size_exp := 0 |}.

Local Lemma pte_pma_assert_true msg :
  ST.Defs.assert_exp' (E := ST.exception) true msg = ST.returnM eq_refl.
Proof. reflexivity. Qed.

Local Lemma pte_pma_bind_return {A B} (a : A) (k : A -> ST.M B) :
  ST.Defs.bind (ST.returnM a) k = k a.
Proof. reflexivity. Qed.

Local Lemma sail_pma_check_pte_selected base size s ram (pa : paddr) :
  Z.rem (bv_unsigned pa) 8 = 0 ->
  exists tr,
    sail_run (registers_and_pte_reads base size)
      (Sail.pmaCheck (ST.Physaddr pa) 8 (ST.Load ST.PageTableEntry) ST.PBMT_PMA false)
      (s, ram)
      (if sail_pte_pma_permission (Sail.matching_pma_region
          (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s) (ST.Physaddr pa) 8)
       then Values.Ok sail_pte_access_info
       else Values.Err (ST.E_Load_Access_Fault tt))
      (s, ram) tr /\ ptw_read_txns base size tr = [].
Proof.
  intro Hrem.
  remember (Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s) (ST.Physaddr pa) 8)
    as selected eqn:Hselected.
  unfold Sail.pmaCheck.
  eexists. split.
  - eapply run_lift_then_catch;
      [intros; reflexivity | econstructor; [reflexivity | constructor] |].
    rewrite <- Hselected.
    destruct selected as [[r_base r_size r_attr r_valid] |]; [|constructor].
    cbn beta iota zeta.
    rewrite mr_bind_return. cbn [Sail.override_PMA sail_pte_pma_permission ST.PMA_Region_attributes].
    rewrite pte_pma_assert_true, mr_lift_return, mr_bind_return.
    destruct (ST.PMA_supports_pte_read r_attr); [|constructor].
    cbn [ST.not].
    unfold Sail.mag_pma_check.
    replace (Sail.is_mag_applicable_access (ST.Load ST.PageTableEntry) 8)
      with (ST.returnM false) by reflexivity.
    rewrite pte_pma_bind_return.
    unfold Sail.is_aligned_paddr.
    change (if 64 =? 32 then 34 else 64) with 64 in *.
    rewrite uint_bv_unsigned64, Hrem. cbn [Z.eqb orb].
    rewrite mr_lift_return, mr_bind_return. constructor.
  - reflexivity.
Qed.

(** The generated PMA computation and RocqVM agree on the allow decision
    under related region tables, before PMP handling or memory requests. *)
Theorem sail_pma_check_pte cfg base size s ram (pa : paddr) :
  R_pte_pma_regions cfg s ->
  paddr_valid pa = true ->
  Z.rem (bv_unsigned pa) 8 = 0 ->
  bv_unsigned pa + 8 < 2 ^ 64 ->
  exists tr,
    sail_run (registers_and_pte_reads base size)
      (Sail.pmaCheck (ST.Physaddr pa) 8 (ST.Load ST.PageTableEntry) ST.PBMT_PMA false)
      (s, ram)
      (match pma_check_access cfg pa W8 AccLoad false true with
       | Some _ => Values.Ok sail_pte_access_info
       | None => Values.Err (ST.E_Load_Access_Fault tt)
       end)
      (s, ram) tr /\ ptw_read_txns base size tr = [].
Proof.
  intros Hregions Hvalid Hrem Haddr.
  destruct (sail_pma_check_pte_selected base size s ram pa Hrem) as [tr [Hrun Htrace]].
  rewrite (sail_pte_pma_lookup_agrees _ _ pa Hregions Haddr) in Hrun.
  unfold pma_check_access. rewrite Hvalid.
  change (width_bytes_Z W8) with 8.
  destruct (lookup_pma (cfg_regions cfg) pa 8) as [attrs |];
    [destruct (pma_pte_read attrs && pma_readable attrs)%bool |];
    exists tr; now split.
Qed.
