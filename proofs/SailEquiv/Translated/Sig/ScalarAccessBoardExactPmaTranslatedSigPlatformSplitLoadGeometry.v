(** * A translated load starting at the SIG platform word stays in one virtual page *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStore
  ScalarAccessBoardExactPmaTranslatedSigPlatformLoadSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_translated_sig_platform_split_load_geometry
    cs priv tlb va walk tlb' :
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk scalar_sig_platform_load_pa tlb') ->
  is_aligned va W8 = false /\ forall paged, scalar_virtual_ranges paged va W8 = [(va, 8%nat)].
Proof.
  intro Htranslate.
  pose proof (scalar_exact_board_translated_alignment_eq cs priv AccLoad tlb va walk
    scalar_sig_platform_load_pa tlb' W8 Htranslate) as Halign.
  pose proof (scalar_direct_translation_page_offset cfg cs priv AccLoad tlb va walk
    scalar_sig_platform_load_pa tlb' Htranslate) as Hoffset.
  split.
  - rewrite <- Halign. reflexivity.
  - intro paged. unfold scalar_virtual_ranges. cbn [width_bytes].
    change (4 = bv_unsigned va mod 4096) in Hoffset.
    rewrite <- Hoffset. destruct paged; reflexivity.
Qed.
