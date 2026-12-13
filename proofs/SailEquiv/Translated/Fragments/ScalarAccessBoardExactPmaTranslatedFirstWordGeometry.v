(** * Physical geometry of the first word of a two-page scalar load *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_exact_board_translated_first_word_page_offset
    cfg cs priv access tlb va w second walk pa tlb' :
  scalar_virtual_ranges true va w = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv access va walk (TransOk pa tlb') ->
  bv_unsigned pa mod 4096 = 4092.
Proof.
  intros Hplan Htranslate.
  pose proof (scalar_direct_translation_page_offset cfg cs priv access tlb
    va walk pa tlb' Htranslate) as Hoffset.
  change (bv_unsigned pa mod 4096 = bv_unsigned va mod 4096) in Hoffset.
  unfold scalar_virtual_ranges in Hplan. cbn [andb] in Hplan.
  destruct (4096 - bv_unsigned va mod 4096 <? Z.of_nat (width_bytes w))
    eqn:Hspill; [|discriminate].
  assert (Hword : Z.to_nat (4096 - bv_unsigned va mod 4096) = 4%nat) by congruence.
  pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(reflexivity)) as Hbound.
  apply (f_equal Z.of_nat) in Hword.
  rewrite Z2Nat.id in Hword by lia.
  clear - Hword Hoffset. lia.
Qed.

Lemma scalar_exact_board_translated_first_word_rom_end
    cfg cs priv access tlb va w second walk pa tlb' :
  scalar_virtual_ranges true va w = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv access va walk (TransOk pa tlb') ->
  0x1000 <= bv_unsigned pa ->
  bv_unsigned pa + 4 <= 0x2000 ->
  pa = Z_to_bv 64 0x1FFC.
Proof.
  intros Hplan Htranslate Hlo Hhi.
  pose proof (scalar_exact_board_translated_first_word_page_offset
    cfg cs priv access tlb va w second walk pa tlb' Hplan Htranslate) as Hoff.
  pose proof (Z.div_mod (bv_unsigned pa) 4096 ltac:(discriminate)) as Hdiv.
  rewrite Hoff in Hdiv.
  apply bv_eq. change (bv_unsigned pa = 0x1FFC).
  clear - Hdiv Hlo Hhi. lia.
Qed.
