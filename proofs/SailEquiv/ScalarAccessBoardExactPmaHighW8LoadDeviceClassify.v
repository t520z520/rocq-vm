(** * Native acceptance and access faults for the high MMIO load fragment *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondRange
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_high_w8_clint_load_classify
    cfg cs priv tlb va len second walk pa tlb' :
  let eff := effective_priv cs priv AccLoad in
  let chunk := scalar_uniform_width pa (snd second) in
  scalar_virtual_ranges true va W8 = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad (fst second) walk (TransOk pa tlb') ->
  scalar_clint_window pa (Z.of_nat (snd second)) ->
  (len = 4%nat /\ snd second = 4%nat /\
    ~ scalar_clint_native_register_rejected pa W4 /\
    pmp_check (csr_pmp cs) eff pa W4 AccLoad = true) \/
  (negb (scalar_aligned_odd_range pa (snd second)) &&
    pmp_check (csr_pmp cs) eff pa chunk AccLoad = true ->
    scalar_clint_native_register_rejected pa chunk).
Proof.
  intros eff chunk Hplan Hwalk Hwindow.
  destruct (negb (scalar_aligned_odd_range pa (snd second)) &&
    pmp_check (csr_pmp cs) eff pa chunk AccLoad) eqn:Hallow.
  - assert (Hdecision : Decision (scalar_clint_native_register_rejected pa chunk)).
    { unfold scalar_clint_native_register_rejected. apply _. }
    destruct (decide (scalar_clint_native_register_rejected pa chunk)) as [Hreject|Haccept].
    + right. intros _. exact Hreject.
    + left.
      destruct (scalar_clint_translated_accepted_second_range cfg cs priv AccLoad tlb
        va W8 len second walk pa tlb' Hplan Hwalk Hwindow Haccept) as (_ & Hlen & Hsecond & _).
      pose proof (scalar_paged_second_range_translated_word_width cfg cs tlb priv va len
        second walk pa tlb' Hplan Hwalk) as Hwidth.
      unfold chunk in *. rewrite Hsecond, Hwidth in Haccept, Hallow.
      apply andb_true_iff in Hallow as [_ Hpmp].
      exact (conj Hlen (conj Hsecond (conj Haccept Hpmp))).
  - right. discriminate.
Qed.

Theorem scalar_exact_board_high_w8_sig_load_classify cs priv len (second : vaddr * nat) :
  let eff := effective_priv cs priv AccLoad in
  let pa := scalar_sig_version_load_pa in
  (0 < len < 8)%nat ->
  snd second = (8 - len)%nat ->
  (len = 4%nat /\ snd second = 4%nat /\
    pmp_check (csr_pmp cs) eff pa W4 AccLoad = true) \/
  (snd second = 4%nat -> pmp_check (csr_pmp cs) eff pa W4 AccLoad = false).
Proof.
  intros eff pa Hlen Hsize.
  destruct (Nat.eq_dec (snd second) 4%nat) as [Hfour|Hother]; [|right; congruence].
  destruct (pmp_check (csr_pmp cs) eff pa W4 AccLoad) eqn:Hpmp.
  - left. split; [lia | now split].
  - right. reflexivity.
Qed.
