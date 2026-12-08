(** * Classifying the first translated CLINT load range *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaTranslatedAcceptedFirstClintRange.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_translated_first_clint_range_cases cfg cs priv tlb
    va w len second walk pa tlb' :
  let chunk := scalar_uniform_width pa len in
  let allowed := negb (scalar_aligned_odd_range pa len) &&
    pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa chunk AccLoad in
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  scalar_clint_window pa (Z.of_nat len) ->
  (allowed = true -> scalar_clint_native_register_rejected pa chunk) \/
  (w = W8 /\ len = 4%nat /\ snd second = 4%nat /\
    pa = scalar_clint_word_address (ScalarClintWordTimerHalf false true) /\
    chunk = W4 /\ scalar_clint_window pa 4 /\ Z.rem (bv_unsigned pa) 4 = 0 /\
    ~ scalar_clint_native_register_rejected pa W4 /\
    pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa W4 AccLoad = true).
Proof.
  intros chunk allowed Hplan Htranslation Hwindow.
  destruct allowed eqn:Hallow.
  - destruct (sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) chunk) eqn:Hwidth.
    + assert (Haccept : ~ scalar_clint_native_register_rejected pa chunk).
      { unfold scalar_clint_native_register_rejected. rewrite Hwidth. discriminate. }
      destruct (scalar_clint_translated_accepted_first_range cfg cs priv AccLoad tlb
        va w len second walk pa tlb' Hplan Htranslation Hwindow Haccept) as
        (Hw & Hfour & Hsecond & Hpa).
      assert (Hchunk : chunk = W4).
      { unfold chunk. rewrite Hfour, Hpa. reflexivity. }
      assert (Hrem : Z.rem (bv_unsigned pa) 4 = 0) by (rewrite Hpa; reflexivity).
      unfold allowed in Hallow.
      apply Bool.andb_true_iff in Hallow as [_ Hpmp].
      rewrite Hchunk in Haccept, Hpmp.
      rewrite Hfour in Hwindow.
      right. exact (conj Hw (conj Hfour (conj Hsecond (conj Hpa
        (conj Hchunk (conj Hwindow (conj Hrem (conj Haccept Hpmp)))))))).
    + left. intros _. exact Hwidth.
  - left. discriminate.
Qed.
