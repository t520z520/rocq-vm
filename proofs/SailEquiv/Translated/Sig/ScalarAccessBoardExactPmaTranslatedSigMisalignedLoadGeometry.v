(** * A SIG aperture read fits in the virtual page used by its successful translation *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_translated_sig_aperture_load_single_virtual_range
    cfg cs priv tlb va walk pa tlb' w paged :
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  range_contains sail_sig_base sail_sig_size pa w = true ->
  scalar_virtual_ranges paged va w = [(va, width_bytes w)].
Proof.
  intros Htranslate Hrange.
  pose proof (scalar_direct_translation_page_offset cfg cs priv AccLoad tlb
    va walk pa tlb' Htranslate) as Hoff.
  unfold range_contains in Hrange. apply bool_decide_eq_true in Hrange.
  change (0x0C000000 <= bv_unsigned pa /\ bv_unsigned pa + width_bytes_Z w <= 0x0C000020)
    in Hrange.
  change (bv_unsigned pa mod 4096 = bv_unsigned va mod 4096) in Hoff.
  assert (Hwidth : 0 < width_bytes_Z w) by (destruct w; reflexivity).
  assert (Hmod : bv_unsigned pa mod 4096 = bv_unsigned pa - 0x0C000000).
  { replace (bv_unsigned pa) with ((bv_unsigned pa - 0x0C000000) + 0xC000 * 4096) at 1 by lia.
    rewrite Z.mod_add by discriminate. apply Z.mod_small. clear - Hrange Hwidth. lia. }
  assert (Hcut : (4096 - bv_unsigned va mod 4096 <? width_bytes_Z w) = false).
  { apply Z.ltb_ge. rewrite <- Hoff, Hmod. clear - Hrange. lia. }
  unfold scalar_virtual_ranges. unfold width_bytes_Z in Hcut.
  rewrite Hcut, andb_false_r. reflexivity.
Qed.
