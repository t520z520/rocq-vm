(** * Actual aligned atomic memory permissions on the Sail RAM aperture *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast CSR Hart PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed SailBareTranslate
  ScalarAccessBoardDataPma ScalarAccessSailPma ScalarAccessBootPma
  ScalarAccessBoardAtomicGeometry ScalarAccessBoardLrPma ScalarAccessBoardLrCheckedRead
  ScalarAccessBoardLrTranslateRead ScalarAccessPmaRangeComposition
  MemComposition ScalarAccessTranslatedRamRead ScalarAccessPmpScan Sv39EquivPmpScan.
From RocqVMProofs.SailEquiv Require ScalarAccessBoardClintCheckedRead.

Import ListNotations.
Open Scope Z_scope.

Local Definition R_atomic_pma_region (region : PMARegion) (sail_region : ST.PMA_Region) :=
  R_scalar_pma_region region sail_region /\
  Instances.generic_neq (EqDecision0 := ST.Decidable_eq_Reservability)
    (ST.PMA_reservability (ST.PMA_Region_attributes sail_region)) ST.RsrvNone =
    pma_lrsc_supported (pma_attrs region).

Local Lemma scalar_atomic_pma_region_pairs :
  Forall2 R_atomic_pma_region (cfg_regions sail_rva20s64_platform) sail_rva20s64_pma_regions.
Proof.
  unfold R_atomic_pma_region.
  cbn beta zeta. repeat (first [constructor | reflexivity | vm_compute; reflexivity]).
Qed.

Local Lemma scalar_atomic_pma_lookup_agrees regions sail_regions (pa : paddr) width :
  Forall2 R_atomic_pma_region regions sail_regions ->
  0 <= width ->
  bv_unsigned pa + width < 2 ^ 64 ->
  match lookup_pma regions pa width,
        Sail.matching_pma_region sail_regions (ST.Physaddr pa) width with
  | Some attrs, Some selected =>
      R_scalar_pma_attributes attrs (ST.PMA_Region_attributes selected) /\
      Instances.generic_neq (EqDecision0 := ST.Decidable_eq_Reservability)
        (ST.PMA_reservability (ST.PMA_Region_attributes selected)) ST.RsrvNone =
        pma_lrsc_supported attrs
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

Theorem sail_board_atomic_matching_ram_region s (pa : paddr) width :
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
    Instances.generic_neq (EqDecision0 := ST.Decidable_eq_Reservability)
      (ST.PMA_reservability (ST.PMA_Region_attributes region)) ST.RsrvNone = true.
Proof.
  intros Hwidth Hlo Hhi Htable. rewrite Htable.
  pose proof (scalar_atomic_pma_lookup_agrees _ _ pa width
    scalar_atomic_pma_region_pairs ltac:(lia) ltac:(lia)) as Hlookup.
  rewrite (ScalarAccessBoardDataPma.scalar_json_ram_data_pma_lookup pa width
    Hlo Hwidth Hhi) in Hlookup.
  destruct (Sail.matching_pma_region sail_rva20s64_pma_regions (ST.Physaddr pa) width)
    as [region|]; [|contradiction].
  destruct Hlookup as ([Hread Hwrite _ _] & Hreservation).
  exists region. repeat split; assumption || reflexivity.
Qed.

Lemma sail_lr_pmp_check_is_load pa width aq rl priv :
  Sail.pmpCheck pa width (ST.LoadReserved (aq, rl, ST.Data)) priv =
  Sail.pmpCheck pa width (ST.Load ST.Data) priv.
Proof. unfold Sail.pmpCheck. reflexivity. Qed.

Lemma sail_sc_pmp_check_is_store pa width aq rl priv :
  Sail.pmpCheck pa width (ST.StoreConditional (aq, rl, ST.Data)) priv =
  Sail.pmpCheck pa width (ST.Store ST.Data) priv.
Proof. unfold Sail.pmpCheck. reflexivity. Qed.

Theorem sail_board_lr_checked_read_w8_from_profile `{FloatOps}
    ram_size cs s rom ram pa priv aq rl :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  0 < ram_size <= 0x80000000 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W8 = true ->
  is_aligned pa W8 = true ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa W8 AccLoad = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  exists trace, sail_run handle
    (Sail.checked_mem_read (ST.LoadReserved (aq, rl, ST.Data)) ST.PBMT_PMA
      (pmp_sail_priv priv) (ST.Physaddr pa) 8 aq (aq && rl) true false)
    (s, mem) (Values.Ok (scalar_sail_lr_ram_read_value ram pa, tt)) (s, mem) trace.
Proof.
  intros board mem handle Hsize Hrange Halign Hrelated Hlegal Hallow Htable Hhtif.
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + 8 <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  destruct (sail_aligned_atomic_virtual_geometry pa AW8 Halign) as [Halign_virt _].
  assert (Halign_phys : Sail.is_aligned_paddr (ST.Physaddr pa) 8 = true) by exact Halign_virt.
  destruct (sail_board_atomic_matching_ram_region s pa 8 ltac:(lia) Hlo ltac:(lia) Htable)
    as (region & Hregion & Hread & _ & Hreservable).
  destruct (sail_lr_pma_check_selected s pa 8 aq rl region Hregion Halign_phys Hread Hreservable)
    as [tpma Hpma].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hpma) as Hpma'.
  destruct (sail_lr_pma_priority_success handle _ _ (pmp_sail_priv priv) _ _ _ _ _ Hpma')
    as [tcheck Hcheck].
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs s ram pa 8 priv AccLoad
    Hrelated Hlegal ltac:(change (0 <= 8 < 18446744073709551616); lia))
    as [tpmp Hpmp].
  change (sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) 8 (ST.Load ST.Data) (pmp_sail_priv priv))
    (s, mem) (scalar_pmp_result AccLoad (pmp_check (csr_pmp cs) priv pa W8 AccLoad))
    (s, mem) tpmp) in Hpmp.
  rewrite Hallow in Hpmp.
  assert (Hpmp' : sail_run handle
      (Sail.pmpCheck (ST.Physaddr pa) 8 (ST.LoadReserved (aq, rl, ST.Data)) (pmp_sail_priv priv))
      (s, mem) None (s, mem) tpmp).
  { now rewrite sail_lr_pmp_check_is_load. }
  destruct (sail_within_mmio_readable_non_mmio_width (vb_ram_base board) (vb_ram_size board)
    s ram pa 8 ltac:(lia) Hhtif
    ltac:(change (34340864 < bv_unsigned pa + 8); lia)
    ltac:(change (201326624 < bv_unsigned pa + 8); lia)) as [tmmio Hmmio].
  assert (Hmmio' : sail_run handle (Sail.within_mmio_readable (ST.Physaddr pa) 8)
    (s, mem) false (s, mem) tmmio).
  { eapply ram_read_run_embeds_into_scalar_board with (sr := (s, ram)) (sr' := (s, ram)).
    exact Hmmio. }
  assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) 8 0 ST.CannotSplit =
      ST.returnM (1, 8)).
  { apply ScalarAccessBoardClintCheckedRead.scalar_clint_split_aligned8.
    unfold is_aligned in Halign. apply bool_decide_eq_true_1 in Halign.
    rewrite Z.rem_mod_nonneg; [exact Halign | |lia].
    apply bv_unsigned_in_range. }
  exact (sail_board_lr_checked_read_ram_w8_from_runs board s mem pa priv aq rl
    tcheck tpmp tmmio ltac:(intros T e [regs memory]; reflexivity) Halign_phys
    Hcheck Hsplit Hpmp' Hmmio' Hrange).
Qed.
