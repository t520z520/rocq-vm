(** * Protection and destination cases for the high fragment of a translated store *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  ScalarAccessBoardClintWordLoadRoute ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondRange
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry
  ScalarAccessBoardExactPmaTranslatedHighStoreRangePmaCases.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_translated_second_store_cases
    cs priv tlb va w len second walk pa tlb' :
  let eff := effective_priv cs priv AccStore in
  let size := snd second in
  let chunk := scalar_uniform_width pa size in
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccStore (fst second) walk (TransOk pa tlb') ->
  pma_check_range cfg pa (Z.of_nat size) AccStore false false = None \/
  (exists attrs fault_pa,
    pma_check_range cfg pa (Z.of_nat size) AccStore false false = Some attrs /\
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa size attrs) = Some fault_pa) \/
  (pma_check_range cfg pa (Z.of_nat size) AccStore false false = Some pma_ram_attrs /\
    (0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + Z.of_nat size <= 0x100000000) /\
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa size pma_ram_attrs) = None) \/
  (pma_check_range cfg pa (Z.of_nat size) AccStore false false = Some pma_mmio_attrs /\
    pa = scalar_board_sig_version_write_pa_focused /\
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa size pma_mmio_attrs) = None) \/
  (pma_check_range cfg pa (Z.of_nat size) AccStore false false = Some pma_mmio_attrs /\
    scalar_clint_window pa (Z.of_nat size) /\
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa size pma_mmio_attrs) = None /\
    (scalar_clint_native_register_rejected pa chunk \/
      (w = W8 /\ len = 4%nat /\ size = 4%nat /\
        (pa = scalar_clint_word_address ScalarClintWordMsip0 \/
         pa = scalar_clint_word_address (ScalarClintWordTimerHalf true false))))).
Proof.
  intros eff size chunk Hplan Htranslate.
  pose proof (scalar_paged_second_range_page_aligned va w len second Hplan) as Hva.
  pose proof (scalar_direct_translation_page_offset cfg cs priv AccStore tlb
    (fst second) walk pa tlb' Htranslate) as Hpa.
  rewrite Hva in Hpa.
  assert (Hsize : 0 < Z.of_nat size).
  { unfold size. clear - Hplan.
    unfold scalar_virtual_ranges in Hplan. cbn [andb] in Hplan.
    set (room := 4096 - bv_unsigned va mod 4096) in *.
    destruct (room <? Z.of_nat (width_bytes w)) eqn:Hspill; [|discriminate].
    apply Z.ltb_lt in Hspill.
    pose proof (f_equal (fun ranges => snd (nth 1 ranges (va, 0%nat))) Hplan) as Hsecond.
    change ((width_bytes w - Z.to_nat room)%nat = snd second) in Hsecond.
    rewrite <- Hsecond.
    assert (Hroom : 0 <= room).
    { unfold room. pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(reflexivity)). lia. }
    pose proof (Z2Nat.id room Hroom). lia. }
  destruct (scalar_exact_board_page_aligned_high_store_pma_cases pa (Z.of_nat size) Hsize Hpa)
    as [Hpma | [(Hpma & Hsig) | [(Hpma & Hclint) | (Hpma & Hram)]]].
  - now left.
  - destruct (scalar_first_denied (scalar_physical_checks cs eff AccStore pa size pma_mmio_attrs))
      as [fault|] eqn:Hdeny.
    + right; left. exists pma_mmio_attrs, fault. split; assumption.
    + right; right; right; left. exact (conj Hpma (conj Hsig eq_refl)).
  - destruct (scalar_first_denied (scalar_physical_checks cs eff AccStore pa size pma_mmio_attrs))
      as [fault|] eqn:Hdeny.
    + right; left. exists pma_mmio_attrs, fault. split; assumption.
    + right; right; right; right. split; [exact Hpma|].
      split; [exact Hclint|]. split; [reflexivity|].
      unfold scalar_clint_native_register_rejected.
      destruct (sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) chunk) eqn:Hdecode.
      * right. apply (scalar_clint_translated_accepted_second_range cfg cs priv AccStore tlb
          va w len second walk pa tlb' Hplan Htranslate Hclint).
        intro Hreject.
        change (sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) chunk = None)
          in Hreject.
        rewrite Hdecode in Hreject. discriminate.
      * left. reflexivity.
  - destruct (scalar_first_denied (scalar_physical_checks cs eff AccStore pa size pma_ram_attrs))
      as [fault|] eqn:Hdeny.
    + right; left. exists pma_ram_attrs, fault. split; assumption.
    + right; right; left. exact (conj Hpma (conj Hram eq_refl)).
Qed.
