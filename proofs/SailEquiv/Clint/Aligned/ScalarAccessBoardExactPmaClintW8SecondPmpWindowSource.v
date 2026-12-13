(** * Store announcement denial on the second word of a CLINT doubleword *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  ScalarAccessBoardExactPmaTimerLoad ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaCompressedClintWideLoadData ScalarAccessBoardExactPmaBareLoadDenial
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintW8FirstWordFaultSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_clint_w8_window_source_store_second_pmp_fault
    (pa : paddr) (source : word64) cs priv tlb :
  let fault := bv_add_Z pa 4 in
  let eff := effective_priv cs priv AccStore in
  scalar_clint_window pa 8 ->
  is_aligned pa W8 = false ->
  scalar_uniform_width pa 8%nat = W4 ->
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore = false ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8 (word_to_le_bytes W8 source)
    [] (StoreFault ExcStoreAccessFault fault [] tlb).
Proof.
  intros fault eff Hrange Halign Hwidth Hbare Hallow Hafter.
  pose proof (scalar_clint_w8_word_split_checks pa cs eff AccStore Hwidth) as Hshape.
  unfold store_scalar_using. rewrite Halign.
  change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) pa W8)
    (word_to_le_bytes W8 source) [] (StoreFault ExcStoreAccessFault fault [] tlb)).
  rewrite Hbare.
  assert (Hsource : scalar_write_ranges translate_addr_direct cfg cs priv [] tlb [(pa, 8%nat)]
    (word_to_le_bytes W8 source) []
    (StoreFault ExcStoreAccessFault (scalar_fault_address pa pa fault) [] tlb)).
  { eapply ScalarWriteRangesPmpFault with (pa := pa) (attrs := pma_mmio_attrs).
    - now apply TransDirect_Bare.
    - apply scalar_clint_window_pma; [lia | exact Hrange | now right].
    - cbv zeta. fold eff. rewrite Hshape, Hallow, Hafter. reflexivity. }
  now rewrite scalar_bare_load_chunk_fault_address in Hsource.
Qed.
