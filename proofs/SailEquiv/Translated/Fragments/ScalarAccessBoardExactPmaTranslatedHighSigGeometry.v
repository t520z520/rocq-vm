(** * A high translated fragment in the SIG aperture starts at its version register *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_exact_board_translated_high_sig_version_address
    cfg cs tlb priv access va len second walk pa tlb' :
  scalar_virtual_ranges true va W8 = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv access (fst second) walk (TransOk pa tlb') ->
  range_contains sail_sig_base sail_sig_size pa W4 = true ->
  pa = Z_to_bv 64 sail_sig_base.
Proof.
  intros Hplan Htranslation Hrange.
  pose proof (scalar_paged_second_range_page_aligned va W8 len second Hplan) as Hva.
  pose proof (scalar_direct_translation_page_offset cfg cs priv access tlb
    (fst second) walk pa tlb' Htranslation) as Hpa.
  rewrite Hva in Hpa.
  unfold range_contains in Hrange. apply bool_decide_eq_true_1 in Hrange.
  change (201326592 <= bv_unsigned pa /\ bv_unsigned pa + 4 <= 201326624) in Hrange.
  pose proof (Z.div_mod (bv_unsigned pa) 4096 ltac:(discriminate)) as Hdiv.
  rewrite Hpa in Hdiv.
  apply bv_eq. change (bv_unsigned pa = 201326592).
  clear -Hrange Hdiv.
  lia.
Qed.
