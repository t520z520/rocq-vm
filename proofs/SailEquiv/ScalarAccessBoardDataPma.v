(** * Pointwise load/store PMA agreement on the concrete Sail board RAM *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  ScalarAccessBoardRamPma ScalarAccessSailPma ScalarAccessBootPma.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_json_ram_data_pma_lookup (pa : paddr) width :
  0x80000000 <= bv_unsigned pa ->
  0 < width ->
  bv_unsigned pa + width <= 0x100000000 ->
  lookup_pma (cfg_regions sail_rva20s64_platform) pa width = Some pma_ram_attrs.
Proof.
  intros Hpa_ram_lower Hwidth Hpa_ram_upper.
  unfold sail_rva20s64_platform, mkPlatformConfig. cbn [cfg_regions].
  unfold lookup_pma.
  destruct (pma_region_contains
    (mkPMARegion (Z_to_bv 64 0x1000) 0x1000 pma_rom_attrs) pa width) eqn:Hrom.
  - exfalso. unfold pma_region_contains in Hrom. apply bool_decide_eq_true in Hrom.
    destruct Hrom as [_ Htop]. cbn [pma_base pma_size] in Htop.
    rewrite Z_to_bv_unsigned in Htop.
    rewrite bv_wrap_small in Htop by (change (bv_modulus 64) with (2^64); lia).
    lia.
  - destruct (pma_region_contains
      (mkPMARegion (Z_to_bv 64 0x02000000) 0x10000000 pma_mmio_attrs) pa width) eqn:Hmmio.
    + exfalso. unfold pma_region_contains in Hmmio. apply bool_decide_eq_true in Hmmio.
      destruct Hmmio as [_ Htop]. cbn [pma_base pma_size] in Htop.
      rewrite Z_to_bv_unsigned in Htop.
      rewrite bv_wrap_small in Htop by (change (bv_modulus 64) with (2^64); lia).
      lia.
    + destruct (pma_region_contains
        (mkPMARegion (Z_to_bv 64 0x80000000) 0x80000000 pma_ram_attrs) pa width) eqn:Hram.
      * cbn [pma_attrs]. reflexivity.
      * exfalso. apply Bool.not_true_iff_false in Hram. apply Hram.
        unfold pma_region_contains. apply bool_decide_eq_true. split.
        -- cbn [pma_base pma_size]. rewrite Z_to_bv_unsigned.
           rewrite bv_wrap_small by (change (bv_modulus 64) with (2^64); lia).
           exact Hpa_ram_lower.
        -- change (bv_unsigned pa + width <= 0x100000000); exact Hpa_ram_upper.
Qed.

Local Lemma scalar_json_ram_data_pma_check (pa : paddr) width (store : bool) :
  0x80000000 <= bv_unsigned pa ->
  0 < width <= 8 ->
  bv_unsigned pa + width <= 0x100000000 ->
  paddr_valid pa = true ->
  pma_check_range sail_rva20s64_platform pa width
    (if store then AccStore else AccLoad) false false = Some pma_ram_attrs.
Proof.
  intros Hlo Hwidth Hhi Hvalid. unfold pma_check_range. rewrite Hvalid.
  rewrite scalar_json_ram_data_pma_lookup by (try assumption; lia).
  destruct store; reflexivity.
Qed.

(** Actual-board PMA permits the interval for both source data operations.
    The corresponding generated Sail check uses the exact configured JSON PMA
    register and returns the aligned/unaligned split classification. *)
Theorem scalar_sail_board_ram_data_pma_check ram_size hid s
    (pa : paddr) width (store : bool) :
  0 < ram_size <= 0x80000000 ->
  0 < width <= 8 ->
  paddr_valid pa = true ->
  0x80000000 <= bv_unsigned pa ->
  bv_unsigned pa + width <= 0x80000000 + ram_size ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    sail_rva20s64_pma_regions ->
  pma_check_range
    (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
    pa width (if store then AccStore else AccLoad) false false = Some pma_ram_attrs /\
  exists trace, sail_run (with_registers reject_effects)
    (Sail.pmaCheck (ST.Physaddr pa) width
      (if store then ST.Store ST.Data else ST.Load ST.Data) ST.PBMT_PMA false)
    s
    (Values.Ok
      (ST.Build_Phys_Mem_Access_Info
        (if Sail.is_aligned_paddr (ST.Physaddr pa) width
         then ST.CannotSplit else ST.CanSplit) 0))
    s trace.
Proof.
  intros Hsize Hwidth Hvalid Hlo Hhi Hregions.
  assert (Htop : bv_unsigned pa + width <= 0x100000000).
  { change (bv_unsigned pa + width <= 0x80000000 + ram_size) in Hhi.
    pose proof (bv_unsigned_in_range 64 pa). lia. }
  assert (Hsource_json : pma_check_range sail_rva20s64_platform pa width
      (if store then AccStore else AccLoad) false false = Some pma_ram_attrs).
  { apply scalar_json_ram_data_pma_check; assumption. }
  assert (Hsource_board : pma_check_range
      (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
      pa width (if store then AccStore else AccLoad) false false = Some pma_ram_attrs).
  { destruct store; unfold pma_check_range; rewrite Hvalid;
      rewrite scalar_sail_board_ram_pma_lookup by (try assumption; lia); reflexivity. }
  split; [exact Hsource_board |].
  assert (Hregions' : Forall2 R_scalar_pma_region
      (cfg_regions sail_rva20s64_platform)
      (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)).
  { rewrite Hregions. destruct scalar_configured_pma_regions_agree as [Hscalar _]. exact Hscalar. }
  destruct (sail_scalar_pma_check_matches_source sail_rva20s64_platform s store pa width
      Hregions' Hwidth ltac:(pose proof (bv_unsigned_in_range 64 pa); lia) Hvalid)
    as [trace Hrun].
  rewrite Hsource_json in Hrun. simpl in Hrun. eauto.
Qed.
