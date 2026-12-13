(** * Readable destinations for a translated high word on the exact board *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedBootRomLoadSource
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardTranslationProfile
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondWord
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardClintWordLoadRoute.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_page_aligned_word_load_pma_cases (pa : paddr) :
  bv_unsigned pa mod 4096 = 0 ->
  pma_check_range cfg pa 4 AccLoad false false = None \/
  pa = scalar_sig_version_load_pa \/
  pa = scalar_boot_rom_load_pa \/
  scalar_clint_window pa 4 \/
  range_contains 0x80000000 0x80000000 pa W4 = true.
Proof.
  intros Hpage. unfold pma_check_range.
  destruct (paddr_valid pa) eqn:Hvalid; [|now left].
  assert (Hzero : pma_region_contains
    (mkPMARegion (Z_to_bv 64 0) 0 pma_mmio_attrs) pa 4 = false).
  { apply bool_decide_false. change (~ (0 <= bv_unsigned pa /\ bv_unsigned pa + 4 <= 0)). lia. }
  cbn [cfg board board_to_platform_cfg sail_rva20s64_board_config cfg_regions lookup_pma
    vb_sail_profile vb_rom_base vb_rom_size vb_clint_base vb_clint_size
    vb_plic_base vb_plic_size vb_uart_base vb_uart_size vb_blk_base vb_blk_size
    vb_ram_base vb_ram_size app].
  destruct (pma_region_contains
    (mkPMARegion (Z_to_bv 64 sail_sig_base) sail_sig_size pma_mmio_attrs) pa 4) eqn:Hsig.
  - right; left. apply bv_eq.
    assert (Hsig_bounds : 0x0C000000 <= bv_unsigned pa /\ bv_unsigned pa + 4 <= 0x0C000020).
    { unfold pma_region_contains in Hsig.
      apply bool_decide_eq_true_1 in Hsig.
      exact Hsig. }
    change (bv_unsigned pa = 0x0C000000).
    pose proof (Z.div_mod (bv_unsigned pa) 4096 ltac:(discriminate)) as Hdiv.
    rewrite Hpage, Z.add_0_r in Hdiv.
    clear - Hsig_bounds Hdiv. lia.
  - cbn [lookup_pma].
    destruct (pma_region_contains
      (mkPMARegion (Z_to_bv 64 0x1000) 0x1000 pma_rom_attrs) pa 4) eqn:Hrom.
    + right; right; left. apply bv_eq.
      unfold pma_region_contains in Hrom. apply bool_decide_eq_true_1 in Hrom.
      change (0x1000 <= bv_unsigned pa /\ bv_unsigned pa + 4 <= 0x2000) in Hrom.
      change (bv_unsigned pa = 0x1000).
      pose proof (Z.div_mod (bv_unsigned pa) 4096 ltac:(discriminate)) as Hdiv.
      rewrite Hpage, Z.add_0_r in Hdiv.
      clear - Hrom Hdiv. lia.
    + cbn [lookup_pma].
      destruct (pma_region_contains
        (mkPMARegion (Z_to_bv 64 0x02000000) 0xC0000 pma_mmio_attrs) pa 4) eqn:Hclint.
      * right; right; right; left. unfold scalar_clint_window.
        unfold pma_region_contains in Hclint.
        apply bool_decide_eq_true_1 in Hclint.
        exact Hclint.
      * cbn [lookup_pma].
        repeat (rewrite Hzero; cbn [lookup_pma]).
        destruct (pma_region_contains
          (mkPMARegion (Z_to_bv 64 0x80000000) 0x80000000 pma_ram_attrs) pa 4) eqn:Hram.
        -- right; right; right; right. exact Hram.
        -- left; reflexivity.
Qed.

Corollary scalar_exact_board_translated_high_load_pma_cases
    cs priv tlb va second walk pa tlb' :
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad (fst second) walk (TransOk pa tlb') ->
  pma_check_range cfg pa 4 AccLoad false false = None \/
  pa = scalar_sig_version_load_pa \/
  pa = scalar_boot_rom_load_pa \/
  scalar_clint_window pa 4 \/
  range_contains 0x80000000 0x80000000 pa W4 = true.
Proof.
  intros Hplan Htranslation.
  apply scalar_exact_board_page_aligned_word_load_pma_cases.
  pose proof (scalar_paged_second_range_page_aligned va W8 4%nat second Hplan) as Hpage.
  pose proof (scalar_direct_translation_page_offset cfg cs priv AccLoad tlb
    (fst second) walk pa tlb' Htranslation) as Hoffset.
  change (bv_unsigned (fst second) mod 4096 = 0) in Hpage.
  change (bv_unsigned pa mod 4096 = bv_unsigned (fst second) mod 4096) in Hoffset.
  now rewrite Hoffset, Hpage.
Qed.
