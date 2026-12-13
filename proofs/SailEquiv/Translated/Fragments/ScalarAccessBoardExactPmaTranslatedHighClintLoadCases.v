(** * Access and device decisions for a translated high CLINT read *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondRange
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_translated_high_clint_load_cases
    cfg cs priv tlb va w len second walk pa tlb' :
  let n := snd second in
  let chunk := scalar_uniform_width pa n in
  let odd := scalar_aligned_odd_range pa n in
  let eff := effective_priv cs priv AccLoad in
  let allowed := negb odd && pmp_check (csr_pmp cs) eff pa chunk AccLoad in
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad (fst second) walk (TransOk pa tlb') ->
  scalar_clint_window pa (Z.of_nat n) ->
  (allowed = true -> scalar_clint_native_register_rejected pa chunk) \/
  (w = W8 /\ len = 4%nat /\ n = 4%nat /\
   scalar_clint_window pa 4 /\ ~ scalar_clint_native_register_rejected pa W4 /\
   pmp_check (csr_pmp cs) eff pa W4 AccLoad = true /\
   (pa = scalar_clint_word_address ScalarClintWordMsip0 \/
    pa = scalar_clint_word_address (ScalarClintWordTimerHalf true false))).
Proof.
  intros n chunk odd eff allowed Hplan Hwalk Hwindow.
  destruct allowed eqn:Hallow.
  - destruct (sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) chunk) eqn:Hregister.
    + assert (Haccept : ~ scalar_clint_native_register_rejected pa chunk).
      { unfold scalar_clint_native_register_rejected. rewrite Hregister. discriminate. }
      destruct (scalar_clint_translated_accepted_second_range cfg cs priv AccLoad tlb
        va w len second walk pa tlb' Hplan Hwalk Hwindow Haccept) as
        (Hwidth & Hlow & Hhigh & Haddress).
      unfold allowed in Hallow. apply Bool.andb_true_iff in Hallow as [_ Hpmp].
      assert (Hword : chunk = W4).
      { unfold chunk, n. rewrite Hhigh. subst w.
        exact (scalar_paged_second_range_translated_word_width cfg cs tlb priv va len second
          walk pa tlb' Hplan Hwalk). }
      unfold n in Hwindow. rewrite Hhigh in Hwindow.
      rewrite Hword in Hpmp, Haccept.
      right. exact (conj Hwidth (conj Hlow (conj Hhigh (conj Hwindow
        (conj Haccept (conj Hpmp Haddress)))))).
    + left. intros _. exact Hregister.
  - left. discriminate.
Qed.
