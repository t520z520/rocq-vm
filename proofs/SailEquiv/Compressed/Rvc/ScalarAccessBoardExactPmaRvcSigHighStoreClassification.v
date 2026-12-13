(** * Classify permissions and device widths for the high fragment of a compressed SIG store *)
From Stdlib Require Import List ZArith Lia.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart PMP Sv39.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessBoardExactPmaTranslatedHighSigGeometry
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaTranslatedHighSigStorePermissionGeometry
  ScalarAccessBoardExactPmaTranslatedHighSigStoreDispatchGeometry
  ScalarAccessBoardExactPmaObservedRvcFpRamLowSigHighStoreFaultSchedule.

Import ListNotations.
Lemma scalar_exact_board_sig_high_store_fault_exhaustive cs eff len count :
  (0 < len < 8)%nat ->
  (len + count = 8)%nat ->
  scalar_exact_board_sig_high_store_fault cs eff len
    scalar_board_sig_version_write_pa_focused count \/
  (len = 4%nat /\ count = 4%nat /\
    pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused W4 AccStore = true).
Proof.
  intros Hlen Hsum.
  pose proof (scalar_sig_version_store_range_cases cs eff count ltac:(lia)) as Hcases.
  unfold scalar_sig_version_store_range_admission in Hcases.
  destruct Hcases as [[-> Hallow]|[[-> Hdeny]|[[Hwidth Hallow]|
    [[Hsize _]|[[Hsize Hdeny]|[Hsize [denied Hdeny]]]]]]].
  - right. assert (len = 4%nat) by lia. subst len.
    split; [reflexivity|]. split; [reflexivity|].
    change ((if pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused W4 AccStore
      then None else Some scalar_board_sig_version_write_pa_focused) = None) in Hallow.
    destruct (pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused W4 AccStore);
      congruence.
  - left. apply SigHighStoreWordPmpFault; [lia|].
    change ((if pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused W4 AccStore
      then None else Some scalar_board_sig_version_write_pa_focused) =
      Some scalar_board_sig_version_write_pa_focused) in Hdeny.
    destruct (pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused W4 AccStore);
      congruence.
  - left. apply SigHighStoreWidthFault; [exact Hallow|].
    pose proof (scalar_sig_version_permitted_fragment_cases cs eff count ltac:(lia) Hallow)
      as [[? Hsize]|[[? Hsize]|[? Hsize]]].
    + exfalso. destruct Hwidth as [?|[?|[?|?]]]; lia.
    + congruence.
    + congruence.
  - left. now apply SigHighStoreNonstandardFault.
  - left. now apply SigHighStoreNativePmpFault.
  - left. destruct Hsize as [Heq | Heq]; subst count.
    + eapply SigHighStoreSplitPmpFault with (count' := 4%nat); [reflexivity|now left|exact Hdeny].
    + eapply SigHighStoreSplitPmpFault with (count' := 6%nat); [reflexivity|now right|exact Hdeny].
Qed.

Lemma scalar_exact_board_translated_rvc_sig_high_store_classify
    cfg cs tlb priv va len second walk pa tlb' :
  scalar_virtual_ranges true va W8 = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccStore (fst second) walk (TransOk pa tlb') ->
  range_contains sail_sig_base sail_sig_size pa W4 = true ->
  scalar_exact_board_sig_high_store_fault cs (effective_priv cs priv AccStore)
    len pa (snd second) \/
  (len = 4%nat /\ snd second = 4%nat /\
    pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa W4 AccStore = true).
Proof.
  intros Hplan Hwalk Hrange.
  rewrite (scalar_exact_board_translated_high_sig_version_address
    cfg cs tlb priv AccStore va len second walk pa tlb' Hplan Hwalk Hrange).
  destruct (scalar_paged_two_range_split va W8 len second Hplan) as (Hfirst & _ & Hsecond).
  change (0 < Z.of_nat len < 8)%Z in Hfirst.
  rewrite Hsecond. cbn [snd]. change (width_bytes W8) with 8%nat.
  apply scalar_exact_board_sig_high_store_fault_exhaustive; lia.
Qed.
