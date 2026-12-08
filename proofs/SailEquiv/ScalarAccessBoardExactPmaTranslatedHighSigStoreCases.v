(** * Native SIG transfers at the start of a translated high page *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry.
Import ListNotations.
Open Scope Z_scope.

Lemma scalar_exact_board_translated_high_sig_address_any_size
    cfg cs tlb priv access va w len second walk (pa : paddr) tlb' size :
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv access (fst second) walk (TransOk pa tlb') ->
  0 < size ->
  sail_sig_base <= bv_unsigned pa ->
  bv_unsigned pa + size <= sail_sig_base + sail_sig_size ->
  pa = Z_to_bv 64 sail_sig_base.
Proof.
  intros Hplan Htranslation Hsize Hbase Hend.
  pose proof (scalar_paged_second_range_page_aligned va w len second Hplan) as Hva.
  pose proof (scalar_direct_translation_page_offset cfg cs priv access tlb
    (fst second) walk pa tlb' Htranslation) as Hpa.
  rewrite Hva in Hpa.
  pose proof (Z.div_mod (bv_unsigned pa) 4096 ltac:(discriminate)) as Hdiv.
  rewrite Hpa in Hdiv.
  apply bv_eq. change (bv_unsigned pa = 201326592).
  change (201326592 <= bv_unsigned pa) in Hbase.
  change (bv_unsigned pa + size <= 201326624) in Hend.
  clear -Hsize Hbase Hend Hdiv.
  lia.
Qed.

Lemma scalar_exact_board_translated_high_sig_native_store_cases
    cfg cs tlb priv va w len second walk (pa : paddr) tlb' fragment source sig :
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccStore (fst second) walk (TransOk pa tlb') ->
  range_contains sail_sig_base sail_sig_size pa fragment = true ->
  pa = Z_to_bv 64 sail_sig_base /\
  sail_sig_transaction (BusStore pa fragment source) sig =
    (match fragment with W4 => BusOk (Z_to_bv 64 0) | _ => BusFault end, sig).
Proof.
  intros Hplan Htranslation Hrange.
  unfold range_contains in Hrange. apply bool_decide_eq_true_1 in Hrange.
  assert (Hsize : 0 < width_bytes_Z fragment) by (destruct fragment; reflexivity).
  pose proof (scalar_exact_board_translated_high_sig_address_any_size cfg cs tlb priv
    AccStore va w len second walk pa tlb' (width_bytes_Z fragment)
    Hplan Htranslation Hsize (proj1 Hrange) (proj2 Hrange)) as Haddress.
  split; [exact Haddress|].
  subst pa. destruct fragment; reflexivity.
Qed.
