(** * Fault address for a denied translated RAM word store *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus
  ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstWord
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry
  ScalarAccessBoardExactPmaTranslatedHighStoreRangePmaCases
  ScalarAccessSourceTranslationTotal.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_translated_high_ram_store_word_fault_address
    cs priv tlb va second walk pa tlb' fault :
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccStore (fst second) walk (TransOk pa tlb') ->
  scalar_first_denied
    (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa 4 pma_ram_attrs) =
    Some fault ->
  scalar_fault_address (fst second) pa fault = fst second.
Proof.
  intros Hplan Hwalk Hdenied.
  assert (Hwidth : scalar_uniform_width pa 4 = W4).
  { pose proof (scalar_paged_second_range_page_aligned va W8 4%nat second Hplan) as Hpage.
    pose proof (scalar_direct_translation_page_offset cfg cs priv AccStore tlb
      (fst second) walk pa tlb' Hwalk) as Hoffset.
    assert (Hpa : bv_unsigned pa mod 4 = 0).
    { rewrite (Znumtheory.Zmod_div_mod 4 4096)
        by (try lia; exists 1024; reflexivity).
      now rewrite Hoffset, Hpage. }
    unfold scalar_uniform_width.
    change (Z.of_nat 4 mod 8 =? 0) with false.
    now rewrite Bool.andb_false_r, Hpa. }
  assert (Hnative : scalar_aligned_odd_range pa 4 = false).
  { unfold scalar_aligned_odd_range. cbn. now rewrite Bool.andb_false_r. }
  unfold scalar_physical_checks in Hdenied.
  rewrite Hnative, Hwidth in Hdenied.
  change (scalar_first_denied
    [(bv_add_Z pa 0, W4,
      pmp_check (csr_pmp cs) (effective_priv cs priv AccStore)
        (bv_add_Z pa 0) W4 AccStore)] = Some fault) in Hdenied.
  rewrite bv_add_Z_0 in Hdenied.
  destruct (pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa W4 AccStore)
    eqn:Hallow; cbn in Hdenied; inversion Hdenied; subst fault.
  unfold scalar_fault_address.
  rewrite Z.sub_diag. apply bv_add_Z_0.
Qed.
