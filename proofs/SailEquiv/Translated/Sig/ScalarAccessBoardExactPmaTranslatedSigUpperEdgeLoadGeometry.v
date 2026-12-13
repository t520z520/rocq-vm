(** * A misaligned load crossing the upper SIG edge stays in its translated page *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessDirectTranslationAlignmentEquality
  ScalarAccessBoardExactPmaSigApertureEdges.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_translated_sig_upper_edge_load_geometry cs priv tlb va walk pa tlb' w :
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bv_unsigned pa < 0x0C000020 < bv_unsigned pa + width_bytes_Z w ->
  is_aligned va w = false /\
  (forall paged, scalar_virtual_ranges paged va w = [(va, width_bytes w)]) /\
  pma_check_range cfg pa (width_bytes_Z w) AccLoad false false = None.
Proof.
  intros Htranslation Hedge.
  assert (Hedge_cross : scalar_sig_aperture_edge_crossing pa (width_bytes_Z w)) by now right.
  assert (Hwidth : 0 < width_bytes_Z w <= 8) by (destruct w; cbv [width_bytes_Z width_bytes]; lia).
  split.
  - rewrite <- (scalar_direct_translation_alignment_eq cfg cs tlb priv AccLoad
      va walk pa tlb' w Htranslation).
    now apply scalar_sig_aperture_edge_crossing_unaligned.
  - split.
    + intro paged.
      pose proof (scalar_direct_translation_page_offset cfg cs priv AccLoad tlb va walk pa tlb'
        Htranslation) as Hoff.
      change (bv_unsigned pa mod 4096 = bv_unsigned va mod 4096) in Hoff.
      assert (Hmod : bv_unsigned pa mod 4096 = bv_unsigned pa - 0x0C000000).
      { replace (bv_unsigned pa) with ((bv_unsigned pa - 0x0C000000) + 0xC000 * 4096)
          at 1 by lia.
        rewrite Z.mod_add by discriminate. apply Z.mod_small. clear - Hedge Hwidth. lia. }
      assert (Hcut : (4096 - bv_unsigned va mod 4096 <? width_bytes_Z w) = false).
      { apply Z.ltb_ge. rewrite <- Hoff, Hmod. clear - Hedge Hwidth. lia. }
      unfold scalar_virtual_ranges. unfold width_bytes_Z in Hcut.
      rewrite Hcut, andb_false_r. reflexivity.
    + now apply scalar_sig_aperture_edge_pma_denied.
Qed.
