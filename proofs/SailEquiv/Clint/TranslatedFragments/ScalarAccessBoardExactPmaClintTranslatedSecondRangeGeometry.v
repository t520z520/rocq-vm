(** * Word width of the translated second range *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_paged_second_range_translated_word_width_access cfg cs tlb priv access va len second walk pa tlb' :
  scalar_virtual_ranges true va W8 = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv access (fst second) walk (TransOk pa tlb') ->
  scalar_uniform_width pa 4%nat = W4.
Proof.
  intros Hplan Htranslate.
  pose proof (scalar_paged_second_range_page_aligned va W8 len second Hplan) as Hva.
  apply (scalar_direct_translation_page_offset cfg cs priv access tlb
    (fst second) walk pa tlb') in Htranslate.
  assert (Hpa : bv_unsigned pa mod 4 = 0).
  { rewrite (Znumtheory.Zmod_div_mod 4 4096)
      by (try lia; exists 1024; reflexivity).
    now rewrite Htranslate, Hva. }
  unfold scalar_uniform_width.
  change (Z.of_nat 4 mod 8 =? 0) with false.
  rewrite Bool.andb_false_r, Hpa. reflexivity.
Qed.
