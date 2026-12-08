(** * Second-fragment PMP denial for split CLINT doublewords *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  ScalarAccessBoardExactPmaTimerLoad ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaCompressedClintWideLoadData ScalarAccessBoardExactPmaBareLoadDenial
  ScalarAccessBoardExactPmaClintW8PlusFourLoadSource
  ScalarAccessBoardExactPmaClintW8PlusFourStoreSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_clint_w8_plus_four_source_load_second_pmp_fault timer cs priv tlb sys :
  let pa := scalar_clint_w8_plus_four_load_addr (Some timer) in
  let fault := bv_add_Z pa 4 in
  let txns := [scalar_clint_word_load_txn (scalar_clint_w8_timer_high_word timer) (sys_clint sys)] in
  let eff := effective_priv cs priv AccLoad in
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff pa W4 AccLoad = true ->
  pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccLoad = false ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8
    txns (LoadFault ExcLoadAccessFault fault tlb) /\
  bus_txns_step (bus_route_step board (MasterHart 0)) txns sys sys.
Proof.
  intros pa fault txns eff Hbare Hallow Hafter. split.
  - assert (Halign : is_aligned pa W8 = false).
    { unfold pa. destruct timer; reflexivity. }
    assert (Hpma : pma_check_range cfg pa 8 AccLoad false false = Some pma_mmio_attrs).
    { unfold pa. destruct timer; reflexivity. }
    unfold load_scalar_using. rewrite Halign.
    change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) pa W8) txns
      (LoadFault ExcLoadAccessFault fault tlb)).
    rewrite Hbare.
    assert (Hsource : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(pa, 8%nat)]
      ([] ++ txns) (LoadFault ExcLoadAccessFault (scalar_fault_address pa pa fault) tlb)).
    { eapply ScalarReadRangesAccessFault with (pa := pa) (attrs := pma_mmio_attrs)
        (ts1 := []) (ts2 := txns).
      - now apply TransDirect_Bare.
      - exact Hpma.
      - now right.
      - assert (Hshape : scalar_physical_checks cs eff AccLoad pa 8%nat pma_mmio_attrs =
          [(pa, W4, pmp_check (csr_pmp cs) eff pa W4 AccLoad);
           (bv_add_Z pa 4, W4, pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccLoad)]).
        { unfold pa. destruct timer; reflexivity. }
        change (scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa 8%nat pma_mmio_attrs)
          txns (inr fault)).
        rewrite Hshape, Hallow, Hafter.
        unfold txns, scalar_clint_word_load_txn.
        rewrite scalar_clint_w8_timer_high_word_addr.
        eapply ScalarReadNext with (result := inr fault). apply ScalarReadDenied. }
    now rewrite scalar_bare_load_chunk_fault_address in Hsource.
  - destruct sys, timer.
    all: econstructor; [eapply Route_CLINT; reflexivity | constructor].
Qed.

Theorem scalar_exact_board_clint_w8_plus_four_source_store_second_pmp_fault timer (source : word64) cs priv tlb :
  let pa := scalar_clint_w8_plus_four_load_addr (Some timer) in
  let fault := bv_add_Z pa 4 in
  let eff := effective_priv cs priv AccStore in
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore = false ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8 (word_to_le_bytes W8 source)
    [] (StoreFault ExcStoreAccessFault fault [] tlb).
Proof.
  intros pa fault eff Hbare Hallow Hafter.
  assert (Halign : is_aligned pa W8 = false).
  { unfold pa. destruct timer; reflexivity. }
  assert (Hshape : scalar_physical_checks cs eff AccStore pa 8%nat pma_mmio_attrs =
    [(pa, W4, pmp_check (csr_pmp cs) eff pa W4 AccStore);
     (bv_add_Z pa 4, W4, pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore)]).
  { unfold pa. destruct timer; reflexivity. }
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
    - exact (scalar_clint_w8_plus_four_store_pma (Some timer)).
    - cbv zeta. fold eff. rewrite Hshape, Hallow, Hafter. reflexivity. }
  now rewrite scalar_bare_load_chunk_fault_address in Hsource.
Qed.
