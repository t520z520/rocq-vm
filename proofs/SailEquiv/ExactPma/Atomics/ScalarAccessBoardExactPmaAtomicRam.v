(** * Exact runtime PMA selection and aligned AMO protection *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast CSR PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  PmpEquiv HartStateEquiv SailBareTranslate SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  ScalarAccessBootPma SailCheckedRamRead ScalarAccessBoardAmoRamPolicy
  ScalarAccessBoardLrPma ScalarAccessBoardAtomicGeometry ScalarAccessPmaRangeComposition
  ScalarAccessPmpScan Sv39EquivPmpScan MemComposition AmoEquivRam.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma
  ScalarAccessBoardRamPma ScalarAccessSailPma ScalarAccessBoardAmoWordRamPolicy.
From RocqVMProofs.SailEquiv Require ScalarAccessBoardClintCheckedRead.

Open Scope Z_scope.
#[local] Existing Instance ST.Decidable_eq_amoop.

Local Lemma exact_sail_matching_pma_attributes regions pa width :
  Forall2 R_scalar_pma_region regions (map scalar_exact_sail_pma_region regions) ->
  0 <= width ->
  bv_unsigned pa + width < 2 ^ 64 ->
  match lookup_pma regions pa width,
        Sail.matching_pma_region (map scalar_exact_sail_pma_region regions)
          (ST.Physaddr pa) width with
  | Some attrs, Some selected =>
      ST.PMA_Region_attributes selected = scalar_exact_sail_pma attrs
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros Hregions Hwidth Hend.
  unfold Sail.matching_pma_region. cbn [Sail.bits_of_physaddr].
  rewrite SailBareTranslate.zero_extend_64_id.
  rewrite ScalarAccessSailPma.scalar_pma_to_bits64 by (pose proof (bv_unsigned_in_range 64 pa); lia).
  induction regions as [|region rest IH].
  - exact I.
  - cbn [map] in Hregions.
    inversion Hregions as [|? ? ? ? Hpair Hrest]; subst.
    destruct Hpair as [Hbase Hsize Hwrap _].
    cbn [map lookup_pma Sail.matching_pma_region_bits_range].
    rewrite (sail_pma_region_match_width pa region (scalar_exact_sail_pma_region region) width
      Hbase Hsize Hwrap Hwidth Hend).
    destruct (pma_region_contains region pa width); [reflexivity|now apply IH].
Qed.

Theorem sail_exact_board_matching_ram_region ram_size s pa width :
  0 < ram_size <= 0x80000000 ->
  0 < width ->
  0x80000000 <= bv_unsigned pa ->
  bv_unsigned pa + width <= 0x80000000 + ram_size ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  exists region,
    Sail.matching_pma_region
      (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s) (ST.Physaddr pa) width = Some region /\
    ST.PMA_Region_attributes region = scalar_exact_sail_pma pma_ram_attrs.
Proof.
  intros Hsize Hwidth Hlo Hhi Htable. rewrite Htable.
  pose proof (proj1 (scalar_exact_board_pma_tables_agree ram_size Hsize)) as Hregions.
  assert (Hend : bv_unsigned pa + width < 2 ^ 64).
  { change (bv_unsigned pa + width < 18446744073709551616). lia. }
  pose proof (exact_sail_matching_pma_attributes _ pa width Hregions ltac:(lia) Hend) as Hselected.
  rewrite (scalar_sail_board_ram_pma_lookup ram_size 0 pa width Hsize Hwidth Hlo Hhi) in Hselected.
  change (match Sail.matching_pma_region (scalar_exact_board_pma_regions ram_size)
    (ST.Physaddr pa) width with
    | Some region => ST.PMA_Region_attributes region = scalar_exact_sail_pma pma_ram_attrs
    | None => False end) in Hselected.
  destruct (Sail.matching_pma_region (scalar_exact_board_pma_regions ram_size)
    (ST.Physaddr pa) width) as [region|]; [|contradiction].
  now exists region.
Qed.

Theorem sail_exact_board_amo_checks_from_profile ram_size cs s rom ram pa priv sop aq rl aw :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory rom ram in
  let access := sail_amo_access sop aq rl in
  let handle := sail_scalar_physical_effects board in
  let eff := pmp_sail_priv priv in
  let w := atomic_width_to_access aw in
  let width := width_bytes_Z w in
  0 < ram_size <= 0x80000000 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  is_aligned pa w = true ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa w AccAMO = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  exists tpma tpmp twritable treadable,
    Sail.is_aligned_paddr (ST.Physaddr pa) width = true /\
    Sail.split_misaligned (ST.Physaddr pa) width 0 ST.CannotSplit = ST.returnM (1, width) /\
    sail_run handle
      (Sail.check_pma_with_pmp_priority access ST.PBMT_PMA eff (ST.Physaddr pa) width true)
      (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) (s, mem) tpma /\
    sail_run handle (Sail.pmpCheck (ST.Physaddr pa) width access eff)
      (s, mem) None (s, mem) tpmp /\
    sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) width)
      (s, mem) false (s, mem) twritable /\
    sail_run handle (Sail.within_mmio_readable (ST.Physaddr pa) width)
      (s, mem) false (s, mem) treadable.
Proof.
  intros board mem access handle eff w width Hsize Hrange Halign Hrelated Hlegal Hallow Htable Hhtif.
  assert (Hwidth : 0 < width <= 8) by (destruct aw; cbv [width w atomic_width_to_access width_bytes_Z width_bytes]; lia).
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + width <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  destruct (sail_aligned_atomic_virtual_geometry pa aw Halign) as [Halign_virt _].
  assert (Halign_phys : Sail.is_aligned_paddr (ST.Physaddr pa) width = true) by exact Halign_virt.
  destruct (sail_exact_board_matching_ram_region ram_size s pa width
    Hsize ltac:(lia) Hlo Hhi Htable) as (region & Hregion & Hattrs).
  destruct (sail_amo_pma_check_selected_aligned s pa width sop aq rl region Hregion Halign_phys
    ltac:(rewrite Hattrs; reflexivity) ltac:(rewrite Hattrs; reflexivity)
    ltac:(rewrite Hattrs; destruct sop, aw; reflexivity)) as (tpma & Hpma).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hpma) as Hpma'.
  destruct (sail_lr_pma_priority_success handle _ _ eff _ _ _ _ _ Hpma')
    as [tcheck Hcheck].
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs s ram pa width priv AccAMO
    Hrelated Hlegal ltac:(change (0 <= width < 18446744073709551616); lia))
    as [tpmp Hpmp].
  change (sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) width (pmp_sail_access AccAMO) eff)
    (s, mem) (scalar_pmp_result AccAMO (pmp_check (csr_pmp cs) priv pa w AccAMO))
    (s, mem) tpmp) in Hpmp.
  rewrite Hallow in Hpmp.
  assert (Hpmp' : sail_run handle (Sail.pmpCheck (ST.Physaddr pa) width access eff)
    (s, mem) None (s, mem) tpmp).
  { unfold access. now rewrite sail_amo_pmp_check_agrees. }
  destruct (sail_within_mmio_readable_non_mmio_width (vb_ram_base board) (vb_ram_size board)
    s ram pa width ltac:(lia) Hhtif
    ltac:(change (34340864 < bv_unsigned pa + width); lia)
    ltac:(change (201326624 < bv_unsigned pa + width); lia)) as [treadable Hreadable].
  destruct (sail_within_mmio_writable_non_mmio_width (vb_ram_base board) (vb_ram_size board)
    s ram pa width ltac:(lia) Hhtif
    ltac:(change (34340864 < bv_unsigned pa + width); lia)
    ltac:(change (201326624 < bv_unsigned pa + width); lia)) as [twritable Hwritable].
  assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) width 0 ST.CannotSplit =
      ST.returnM (1, width)).
  { destruct aw.
    - apply sail_split_misaligned_aligned4.
      unfold is_aligned in Halign. apply bool_decide_eq_true_1 in Halign.
      rewrite Z.rem_mod_nonneg; [exact Halign | apply bv_unsigned_in_range | lia].
    - apply ScalarAccessBoardClintCheckedRead.scalar_clint_split_aligned8.
      unfold is_aligned in Halign. apply bool_decide_eq_true_1 in Halign.
      rewrite Z.rem_mod_nonneg; [exact Halign | apply bv_unsigned_in_range | lia]. }
  exists tcheck, tpmp, twritable, treadable. repeat split; try assumption.
  - eapply ram_read_run_embeds_into_scalar_board with (sr := (s, ram)) (sr' := (s, ram)).
    exact Hwritable.
  - eapply ram_read_run_embeds_into_scalar_board with (sr := (s, ram)) (sr' := (s, ram)).
    exact Hreadable.
Qed.
