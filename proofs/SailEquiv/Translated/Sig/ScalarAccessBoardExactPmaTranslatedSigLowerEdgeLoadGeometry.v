(** * A load crossing the lower SIG edge faults on its first translated range *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessDirectTranslationAlignmentEquality
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaSigApertureEdges
  ScalarAccessBoardExactPmaTranslatedFirstLoadPmaCases.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_translated_sig_lower_edge_load_geometry cs priv tlb va walk pa tlb' w :
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bv_unsigned pa < 0x0C000000 < bv_unsigned pa + width_bytes_Z w ->
  is_aligned va w = false /\ exists len second,
    scalar_virtual_ranges true va w = [(va, len); second] /\
    pma_check_range cfg pa (Z.of_nat len) AccLoad false false = None.
Proof.
  intros Htranslation Hedge.
  assert (Hedge_cross : scalar_sig_aperture_edge_crossing pa (width_bytes_Z w)) by now left.
  assert (Hwidth : 0 < width_bytes_Z w <= 8) by (destruct w; cbv [width_bytes_Z width_bytes]; lia).
  split.
  - rewrite <- (scalar_direct_translation_alignment_eq cfg cs tlb priv AccLoad va walk
      pa tlb' w Htranslation).
    now apply scalar_sig_aperture_edge_crossing_unaligned.
  - pose proof (scalar_direct_translation_page_offset cfg cs priv AccLoad tlb va walk pa tlb'
      Htranslation) as Hoff.
    change (bv_unsigned pa mod 4096 = bv_unsigned va mod 4096) in Hoff.
    assert (Hmod : bv_unsigned pa mod 4096 = bv_unsigned pa - 0x0BFFF000).
    { replace (bv_unsigned pa) with ((bv_unsigned pa - 0x0BFFF000) + 0xBFFF * 4096)
        at 1 by lia.
      rewrite Z.mod_add by discriminate. apply Z.mod_small. clear - Hedge Hwidth. lia. }
    assert (Hcut : (4096 - bv_unsigned va mod 4096 <? width_bytes_Z w) = true).
    { apply Z.ltb_lt. rewrite <- Hoff, Hmod. clear - Hedge. lia. }
    unfold width_bytes_Z in Hcut.
    assert (Hplan : exists len second, scalar_virtual_ranges true va w = [(va, len); second]).
    { unfold scalar_virtual_ranges. cbn [andb]. rewrite Hcut. now eexists _, _. }
    destruct Hplan as (len & second & Hplan).
    exists len, second. split; [exact Hplan|].
    destruct (scalar_exact_board_translated_first_load_pma_cases cs priv tlb va w len second
      walk pa tlb' Hplan Htranslation) as [Hnone | [(_ & Hrom) | [(_ & Hclint) | (_ & Hram)]]].
    + exact Hnone.
    + exfalso. clear - Hedge Hwidth Hrom. lia.
    + unfold scalar_clint_window in Hclint. exfalso. clear - Hedge Hwidth Hclint. lia.
    + exfalso. clear - Hedge Hram. lia.
Qed.
