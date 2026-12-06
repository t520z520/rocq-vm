(** * Aligned AMO.D physical access policy on the scalar board *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast CSR PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  PmpEquiv HartStateEquiv SailBareTranslate SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  ScalarAccessBoardDataPma ScalarAccessSailPma ScalarAccessBootPma
  ScalarAccessBoardLrPma ScalarAccessBoardAtomicGeometry ScalarAccessPmaRangeComposition
  ScalarAccessPmpScan Sv39EquivPmpScan MemComposition AmoEquivRam.
From RocqVMProofs.SailEquiv Require ScalarAccessBoardClintCheckedRead.

Open Scope Z_scope.

Local Definition R_amo_d_pma_region (region : PMARegion) (sail_region : ST.PMA_Region) :=
  R_scalar_pma_region region sail_region /\
  (forall sop, Sail.pma_allows_atomic_op
    (ST.PMA_atomic_support (ST.PMA_Region_attributes sail_region)) sop 8 =
    pma_amo_supported (pma_attrs region)).

Local Lemma scalar_amo_d_pma_region_pairs :
  Forall2 R_amo_d_pma_region (cfg_regions sail_rva20s64_platform) sail_rva20s64_pma_regions.
Proof.
  unfold R_amo_d_pma_region.
  cbn beta zeta. repeat (first [constructor | reflexivity | intro sop; destruct sop; reflexivity | vm_compute; reflexivity]).
Qed.

Local Lemma scalar_amo_d_pma_lookup_agrees regions sail_regions (pa : paddr) width :
  Forall2 R_amo_d_pma_region regions sail_regions ->
  0 <= width ->
  bv_unsigned pa + width < 2 ^ 64 ->
  match lookup_pma regions pa width,
        Sail.matching_pma_region sail_regions (ST.Physaddr pa) width with
  | Some attrs, Some selected =>
      R_scalar_pma_attributes attrs (ST.PMA_Region_attributes selected) /\
      (forall sop, Sail.pma_allows_atomic_op
        (ST.PMA_atomic_support (ST.PMA_Region_attributes selected)) sop 8 =
        pma_amo_supported attrs)
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros Hregions Hwidth Hend.
  unfold Sail.matching_pma_region. cbn [Sail.bits_of_physaddr].
  rewrite SailBareTranslate.zero_extend_64_id.
  rewrite ScalarAccessSailPma.scalar_pma_to_bits64 by (pose proof (bv_unsigned_in_range 64 pa); lia).
  induction Hregions as [|region selected regions sail_regions Hpair Hrest IH].
  - exact I.
  - destruct Hpair as ([Hbase Hsize Hwrap Hattrs] & Hatomic).
    cbn [lookup_pma Sail.matching_pma_region_bits_range].
    rewrite (sail_pma_region_match_width pa region selected width
      Hbase Hsize Hwrap Hwidth Hend).
    destruct (pma_region_contains region pa width); [now split|exact IH].
Qed.

Theorem sail_board_amo_d_matching_ram_region s (pa : paddr) width :
  0 < width ->
  0x80000000 <= bv_unsigned pa ->
  bv_unsigned pa + width <= 0x100000000 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  exists region,
    Sail.matching_pma_region
      (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
      (ST.Physaddr pa) width = Some region /\
    ST.PMA_readable (ST.PMA_Region_attributes region) = true /\
    ST.PMA_writable (ST.PMA_Region_attributes region) = true /\
    (forall sop, Sail.pma_allows_atomic_op
      (ST.PMA_atomic_support (ST.PMA_Region_attributes region)) sop 8 = true).
Proof.
  intros Hwidth Hlo Hhi Htable. rewrite Htable.
  pose proof (scalar_amo_d_pma_lookup_agrees _ _ pa width
    scalar_amo_d_pma_region_pairs ltac:(lia) ltac:(lia)) as Hlookup.
  rewrite (ScalarAccessBoardDataPma.scalar_json_ram_data_pma_lookup pa width
    Hlo Hwidth Hhi) in Hlookup.
  destruct (Sail.matching_pma_region sail_rva20s64_pma_regions (ST.Physaddr pa) width)
    as [region|]; [|contradiction].
  destruct Hlookup as ([Hread Hwrite _ _] & Hatomic).
  exists region. repeat split; assumption || reflexivity.
Qed.

Local Lemma scalar_amo_d_pma_assert_true msg :
  ST.Defs.assert_exp' (E := ST.exception) true msg = ST.returnM eq_refl.
Proof. reflexivity. Qed.

Theorem sail_amo_d_pma_check_selected s (pa : paddr) sop aq rl region :
  Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pa) 8 = Some region ->
  Sail.is_aligned_paddr (ST.Physaddr pa) 8 = true ->
  ST.PMA_readable (ST.PMA_Region_attributes region) = true ->
  ST.PMA_writable (ST.PMA_Region_attributes region) = true ->
  Sail.pma_allows_atomic_op (ST.PMA_atomic_support (ST.PMA_Region_attributes region))
    sop 8 = true ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.pmaCheck (ST.Physaddr pa) 8
      (sail_amo_access sop aq rl) ST.PBMT_PMA true)
    s (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) s trace.
Proof.
  intros Hselected Haligned Hreadable Hwritable Hatomic.
  assert (Hmag : Sail.mag_pma_check (ST.PMA_Region_attributes region)
      (sail_amo_access sop aq rl) (ST.Physaddr pa) 8 =
      ST.returnM (Values.Ok (ST.CannotSplit, 0))).
  { unfold Sail.mag_pma_check. cbn [Sail.is_mag_applicable_access sail_amo_access].
    rewrite Haligned. reflexivity. }
  unfold Sail.pmaCheck. eexists. eapply run_lift_then_catch.
  - intros. reflexivity.
  - econstructor; [reflexivity | constructor].
  - rewrite Hselected. destruct region as [base size attributes include].
    cbn beta iota zeta. cbn [Sail.override_PMA sail_amo_access].
    change (ST.PMA_writable attributes = true) in Hwritable.
    change (ST.PMA_readable attributes = true) in Hreadable.
    change (Sail.pma_allows_atomic_op (ST.PMA_atomic_support attributes) sop 8 = true)
      in Hatomic.
    change (Sail.mag_pma_check attributes
      (sail_amo_access sop aq rl) (ST.Physaddr pa) 8 =
      ST.returnM (Values.Ok (ST.CannotSplit, 0))) in Hmag.
    rewrite scalar_amo_d_pma_assert_true, mr_lift_return.
    rewrite mr_bind_return. cbn beta iota zeta.
    rewrite Hreadable, Hwritable, Hatomic. cbn [andb].
    rewrite mr_bind_return. cbn beta iota zeta.
    rewrite Hmag, mr_lift_return, mr_bind_return.
    destruct sop; cbn beta iota zeta; rewrite mr_bind_return; constructor.
Qed.

Lemma sail_amo_pmp_check_agrees pa width sop aq rl priv :
  Sail.pmpCheck pa width (sail_amo_access sop aq rl) priv =
  Sail.pmpCheck pa width (pmp_sail_access AccAMO) priv.
Proof. unfold Sail.pmpCheck. reflexivity. Qed.

(** The same generated protection results feed announcement, read and
    commit. The matched PMP scan uses the source AccAMO decision with
    both permissions required. *)
Theorem sail_board_amo_d_checks_from_profile ram_size cs s rom ram pa priv sop aq rl :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory rom ram in
  let access := sail_amo_access sop aq rl in
  let handle := sail_scalar_physical_effects board in
  let eff := pmp_sail_priv priv in
  0 < ram_size <= 0x80000000 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W8 = true ->
  is_aligned pa W8 = true ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa W8 AccAMO = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  exists tpma tpmp twritable treadable,
    Sail.is_aligned_paddr (ST.Physaddr pa) 8 = true /\
    Sail.split_misaligned (ST.Physaddr pa) 8 0 ST.CannotSplit = ST.returnM (1, 8) /\
    sail_run handle
      (Sail.check_pma_with_pmp_priority access ST.PBMT_PMA eff (ST.Physaddr pa) 8 true)
      (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) (s, mem) tpma /\
    sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 8 access eff)
      (s, mem) None (s, mem) tpmp /\
    sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 8)
      (s, mem) false (s, mem) twritable /\
    sail_run handle (Sail.within_mmio_readable (ST.Physaddr pa) 8)
      (s, mem) false (s, mem) treadable.
Proof.
  intros board mem access handle eff Hsize Hrange Halign Hrelated Hlegal Hallow Htable Hhtif.
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + 8 <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  destruct (sail_aligned_atomic_virtual_geometry pa AW8 Halign) as [Halign_virt _].
  assert (Halign_phys : Sail.is_aligned_paddr (ST.Physaddr pa) 8 = true) by exact Halign_virt.
  destruct (sail_board_amo_d_matching_ram_region s pa 8 ltac:(lia) Hlo ltac:(lia) Htable)
    as (region & Hregion & Hread & Hwrite & Hatomic).
  destruct (sail_amo_d_pma_check_selected s pa sop aq rl region Hregion Halign_phys
    Hread Hwrite (Hatomic sop)) as [tpma Hpma].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hpma) as Hpma'.
  destruct (sail_lr_pma_priority_success handle _ _ eff _ _ _ _ _ Hpma')
    as [tcheck Hcheck].
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs s ram pa 8 priv AccAMO
    Hrelated Hlegal ltac:(change (0 <= 8 < 18446744073709551616); lia))
    as [tpmp Hpmp].
  change (sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) 8 (pmp_sail_access AccAMO) eff)
    (s, mem) (scalar_pmp_result AccAMO (pmp_check (csr_pmp cs) priv pa W8 AccAMO))
    (s, mem) tpmp) in Hpmp.
  rewrite Hallow in Hpmp.
  assert (Hpmp' : sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 8 access eff)
    (s, mem) None (s, mem) tpmp).
  { unfold access. now rewrite sail_amo_pmp_check_agrees. }
  destruct (sail_within_mmio_readable_non_mmio_width (vb_ram_base board) (vb_ram_size board)
    s ram pa 8 ltac:(lia) Hhtif
    ltac:(change (34340864 < bv_unsigned pa + 8); lia)
    ltac:(change (201326624 < bv_unsigned pa + 8); lia)) as [treadable Hreadable].
  destruct (sail_within_mmio_writable_non_mmio_width (vb_ram_base board) (vb_ram_size board)
    s ram pa 8 ltac:(lia) Hhtif
    ltac:(change (34340864 < bv_unsigned pa + 8); lia)
    ltac:(change (201326624 < bv_unsigned pa + 8); lia)) as [twritable Hwritable].
  assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) 8 0 ST.CannotSplit =
      ST.returnM (1, 8)).
  { apply ScalarAccessBoardClintCheckedRead.scalar_clint_split_aligned8.
    unfold is_aligned in Halign. apply bool_decide_eq_true_1 in Halign.
    rewrite Z.rem_mod_nonneg; [exact Halign | |lia].
    apply bv_unsigned_in_range. }
  exists tcheck, tpmp, twritable, treadable. repeat split; try assumption.
  - eapply ram_read_run_embeds_into_scalar_board with (sr := (s, ram)) (sr' := (s, ram)).
    exact Hwritable.
  - eapply ram_read_run_embeds_into_scalar_board with (sr := (s, ram)) (sr' := (s, ram)).
    exact Hreadable.
Qed.
