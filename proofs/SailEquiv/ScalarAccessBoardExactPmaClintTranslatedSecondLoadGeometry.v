(** * Page alignment of a translated high load fragment *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_paged_second_range_page_aligned va w len second :
  scalar_virtual_ranges true va w = [(va, len); second] ->
  bv_unsigned (fst second) mod 4096 = 0.
Proof.
  unfold scalar_virtual_ranges. cbn [andb].
  set (u := bv_unsigned va).
  set (room := 4096 - u mod 4096).
  destruct (room <? Z.of_nat (width_bytes w)); [|discriminate].
  intro Hplan.
  pose proof (f_equal (fun ranges => fst (nth 1 ranges (va, 0%nat))) Hplan) as Haddress.
  change (bv_add_Z va room = fst second) in Haddress.
  rewrite <- Haddress, bv_add_Z_unsigned.
  unfold bv_wrap, bv_modulus. fold u.
  rewrite <- (Znumtheory.Zmod_div_mod 4096 (2 ^ Z.of_N 64))
    by (try lia; exists 4503599627370496; reflexivity).
  unfold room.
  pose proof (Z.div_mod u 4096 ltac:(lia)) as Hdiv.
  replace (u + (4096 - u mod 4096)) with (0 + (u / 4096 + 1) * 4096) by lia.
  now rewrite Z.mod_add by lia.
Qed.

Lemma scalar_paged_second_range_translated_word_width cfg cs tlb priv va len second walk pa tlb' :
  scalar_virtual_ranges true va W8 = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad (fst second) walk (TransOk pa tlb') ->
  scalar_uniform_width pa 4%nat = W4.
Proof.
  intros Hplan Htranslate.
  pose proof (scalar_paged_second_range_page_aligned va W8 len second Hplan) as Hva.
  apply (scalar_direct_translation_page_offset cfg cs priv AccLoad tlb
    (fst second) walk pa tlb') in Htranslate.
  assert (Hpa : bv_unsigned pa mod 4 = 0).
  { rewrite (Znumtheory.Zmod_div_mod 4 4096)
      by (try lia; exists 1024; reflexivity).
    now rewrite Htranslate, Hva. }
  unfold scalar_uniform_width.
  change (Z.of_nat 4 mod 8 =? 0) with false.
  rewrite Bool.andb_false_r, Hpa. reflexivity.
Qed.
