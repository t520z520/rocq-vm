(** * Source CLINT doubleword accesses denied by PMP at the first W4 fragment *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBareLoadDenial
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintW8FirstWordFaultSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Local Lemma scalar_clint_w8_word_split_unaligned pa :
  scalar_uniform_width pa 8%nat = W4 ->
  is_aligned pa W8 = false.
Proof.
  intro Hwidth. unfold is_aligned. apply bool_decide_false.
  change (bv_unsigned pa mod 8 <> 0).
  intro Haligned. unfold scalar_uniform_width in Hwidth.
  cbn beta zeta in Hwidth. rewrite Haligned in Hwidth. discriminate.
Qed.

Theorem scalar_exact_board_clint_w8_source_load_first_pmp_fault pa cs priv tlb :
  let eff := effective_priv cs priv AccLoad in
  scalar_clint_window pa 8 ->
  scalar_uniform_width pa 8%nat = W4 ->
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff pa W4 AccLoad = false ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8
    [] (LoadFault ExcLoadAccessFault pa tlb).
Proof.
  intros eff Hrange Hwidth Hbare Hdeny.
  unfold load_scalar_using. rewrite (scalar_clint_w8_word_split_unaligned pa Hwidth).
  change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) pa W8)
    [] (LoadFault ExcLoadAccessFault pa tlb)).
  rewrite Hbare.
  assert (Hsource : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
    [(pa, 8%nat)] ([] ++ []) (LoadFault ExcLoadAccessFault (scalar_fault_address pa pa pa) tlb)).
  { eapply ScalarReadRangesAccessFault with (pa := pa) (attrs := pma_mmio_attrs).
    - now apply TransDirect_Bare.
    - apply scalar_clint_window_pma; [lia | exact Hrange | now left].
    - now right.
    - change (scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa
        8%nat pma_mmio_attrs) [] (inr pa)).
      rewrite scalar_clint_w8_word_split_checks, Hdeny by exact Hwidth.
      apply ScalarReadDenied. }
  now rewrite scalar_bare_load_chunk_fault_address in Hsource.
Qed.

Theorem scalar_exact_board_clint_w8_source_store_first_pmp_fault pa source cs priv tlb :
  let eff := effective_priv cs priv AccStore in
  scalar_clint_window pa 8 ->
  scalar_uniform_width pa 8%nat = W4 ->
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = false ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8 (word_to_le_bytes W8 source)
    [] (StoreFault ExcStoreAccessFault pa [] tlb).
Proof.
  intros eff Hrange Hwidth Hbare Hdeny.
  unfold store_scalar_using. rewrite (scalar_clint_w8_word_split_unaligned pa Hwidth).
  change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) pa W8)
    (word_to_le_bytes W8 source) [] (StoreFault ExcStoreAccessFault pa [] tlb)).
  rewrite Hbare.
  assert (Hsource : scalar_write_ranges translate_addr_direct cfg cs priv [] tlb [(pa, 8%nat)]
    (word_to_le_bytes W8 source) []
    (StoreFault ExcStoreAccessFault (scalar_fault_address pa pa pa) [] tlb)).
  { eapply ScalarWriteRangesPmpFault with (pa := pa) (attrs := pma_mmio_attrs).
    - now apply TransDirect_Bare.
    - apply scalar_clint_window_pma; [lia | exact Hrange | now right].
    - cbv zeta. fold eff.
      rewrite scalar_clint_w8_word_split_checks, Hdeny by exact Hwidth. reflexivity. }
  now rewrite scalar_bare_load_chunk_fault_address in Hsource.
Qed.
