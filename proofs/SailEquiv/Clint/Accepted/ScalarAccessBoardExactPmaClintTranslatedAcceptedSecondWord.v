(** * Accepted CLINT registers for a translated W8 high word *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVMProofs.SailEquiv Require Import ClintEquiv_TimerW4Store
  ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintAlignedLoadRegister
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_clint_translated_accepted_second_word cfg cs tlb priv access va len
    second walk pa tlb' :
  scalar_virtual_ranges true va W8 = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv access (fst second) walk (TransOk pa tlb') ->
  scalar_clint_window pa 4 ->
  ~ scalar_clint_native_register_rejected pa W4 ->
  pa = scalar_clint_word_address ScalarClintWordMsip0 \/
  pa = scalar_clint_word_address (ScalarClintWordTimerHalf true false).
Proof.
  intros Hplan Htranslation Hwindow Haccept.
  pose proof (scalar_paged_second_range_page_aligned va W8 len second Hplan) as Hva.
  pose proof (scalar_direct_translation_page_offset cfg cs priv access tlb
    (fst second) walk pa tlb' Htranslation) as Hpa.
  rewrite Hva in Hpa.
  destruct (scalar_clint_native_load_target_of_decoder pa W4 Hwindow Haccept) as [target ->].
  destruct target as [|compare high]; [now left|].
  destruct compare, high; try (now right);
    vm_compute in Hpa; discriminate.
Qed.
