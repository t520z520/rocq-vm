(** * Source doubleword accesses whose first W4 fragment faults in CLINT *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClintWordWindowRoute
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintSplitWindowSource
  ScalarAccessBoardExactPmaBareLoadDenial.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Definition scalar_clint_w8_first_word_fault pa : Prop :=
  scalar_clint_window pa 8 /\ is_aligned pa W8 = false /\
  scalar_uniform_width pa 8%nat = W4 /\
  ~ scalar_clint_word_register_offset (bv_unsigned pa - 0x02000000).

Lemma scalar_clint_w8_word_split_checks pa cs eff acc :
  scalar_uniform_width pa 8%nat = W4 ->
  scalar_physical_checks cs eff acc pa 8%nat pma_mmio_attrs =
    [(pa, W4, pmp_check (csr_pmp cs) eff pa W4 acc);
     (bv_add_Z pa 4, W4, pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 acc)].
Proof.
  intro Hwidth.
  pose proof (scalar_clint_window_split_native pa W8) as Hnative.
  change (scalar_aligned_odd_range pa 8%nat = false) in Hnative.
  unfold scalar_physical_checks. rewrite Hnative, Hwidth.
  assert (Hzero : bv_add_Z pa 0 = pa).
  { apply bv_eq. rewrite bv_add_Z_unsigned, Z.add_0_r.
    apply bv_wrap_small, bv_unsigned_in_range. }
  replace (8 / width_bytes W4)%nat with 2%nat by reflexivity.
  change ([(bv_add_Z pa 0, W4, pmp_check (csr_pmp cs) eff (bv_add_Z pa 0) W4 acc);
    (bv_add_Z pa 4, W4, pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 acc)] =
    [(pa, W4, pmp_check (csr_pmp cs) eff pa W4 acc);
    (bv_add_Z pa 4, W4, pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 acc)]).
  now rewrite Hzero.
Qed.

Local Lemma scalar_clint_w8_first_word_fault_routes pa sys source :
  scalar_clint_w8_first_word_fault pa ->
  bus_txns_step (bus_route_step board (MasterHart 0))
    [scalar_clint_window_load_fault_txn pa W4] sys sys /\
  bus_txns_step (bus_route_step board (MasterHart 0))
    [scalar_clint_window_store_fault_txn pa W4 source] sys sys.
Proof.
  intros ([Hlow Hhigh] & _ & _ & Hreject).
  destruct sys as [harts rom ram clint plic uart blk sig].
  destruct (scalar_clint_word_window_rejected_transactions pa clint
    (le_bytes_to_word64 (word_to_le_bytes W4 source)) RData
    ltac:(lia) ltac:(lia) Hreject) as [Hload Hstore].
  split; econstructor; [eapply Route_CLINT | constructor | eapply Route_CLINT | constructor].
  all: try solve [change (range_contains 0x02000000 0xC0000 pa W4 = true);
    apply bool_decide_true; change (0x02000000 <= bv_unsigned pa /\
      bv_unsigned pa + 4 <= 0x020C0000); lia].
  - exact Hload.
  - exact Hstore.
Qed.

Theorem scalar_exact_board_clint_w8_first_word_source_load_fault pa cs priv tlb sys :
  let eff := effective_priv cs priv AccLoad in
  let txn := scalar_clint_window_load_fault_txn pa W4 in
  scalar_clint_w8_first_word_fault pa ->
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff pa W4 AccLoad = true ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8
    [txn] (LoadFault ExcLoadAccessFault pa tlb) /\
  bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys.
Proof.
  intros eff txn Hscope Hbare Hallow.
  pose proof Hscope as (Hrange & Halign & Hwidth & _).
  split.
  - unfold load_scalar_using. rewrite Halign.
    change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) pa W8)
      [txn] (LoadFault ExcLoadAccessFault pa tlb)).
    rewrite Hbare.
    assert (Hsource : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      [(pa, 8%nat)] ([] ++ [txn])
      (LoadFault ExcLoadAccessFault (scalar_fault_address pa pa pa) tlb)).
    { eapply ScalarReadRangesAccessFault with (pa := pa) (attrs := pma_mmio_attrs).
      - now apply TransDirect_Bare.
      - apply scalar_clint_window_pma; [lia | exact Hrange | now left].
      - now right.
      - change (scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa
          8%nat pma_mmio_attrs) [txn] (inr pa)).
        rewrite scalar_clint_w8_word_split_checks, Hallow by exact Hwidth.
        apply ScalarReadBusFault. }
    now rewrite scalar_bare_load_chunk_fault_address in Hsource.
  - exact (proj1 (scalar_clint_w8_first_word_fault_routes pa sys (Z_to_bv 64 0) Hscope)).
Qed.

Theorem scalar_exact_board_clint_w8_first_word_source_store_fault pa source cs priv tlb sys :
  let eff := effective_priv cs priv AccStore in
  let txn := scalar_clint_window_store_fault_txn pa W4 source in
  scalar_clint_w8_first_word_fault pa ->
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore = true ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8 (word_to_le_bytes W8 source)
    [txn] (StoreFault ExcStoreAccessFault pa [] tlb) /\
  bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys.
Proof.
  intros eff txn Hscope Hbare Hfirst Hsecond.
  pose proof Hscope as (Hrange & Halign & Hwidth & _).
  assert (Hchecks : scalar_physical_checks cs eff AccStore pa 8%nat pma_mmio_attrs =
      [(pa, W4, true); (bv_add_Z pa 4, W4, true)]).
  { now rewrite scalar_clint_w8_word_split_checks, Hfirst, Hsecond. }
  split.
  - unfold store_scalar_using. rewrite Halign.
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) pa W8)
      (word_to_le_bytes W8 source) [txn] (StoreFault ExcStoreAccessFault pa [] tlb)).
    rewrite Hbare.
    assert (Hsource : scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      [(pa, 8%nat)] (word_to_le_bytes W8 source) ([] ++ [txn])
      (StoreFault ExcStoreAccessFault (scalar_fault_address pa pa pa) [] tlb)).
    { eapply ScalarWriteRangesBusFault with (pa := pa) (attrs := pma_mmio_attrs)
        (ts1 := []) (ts2 := [txn]).
      - now apply TransDirect_Bare.
      - apply scalar_clint_window_pma; [lia | exact Hrange | now right].
      - cbv zeta. fold eff. now rewrite Hchecks.
      - cbv zeta. fold eff. rewrite Hchecks.
        exists (Some pa), [txn]. split; [|split; reflexivity].
        replace (firstn 8 (word_to_le_bytes W8 source)) with (word_to_le_bytes W8 source)
          by (symmetry; apply firstn_all2; rewrite length_word_to_le_bytes; reflexivity).
        unfold txn, scalar_clint_window_store_fault_txn.
        apply ScalarWriteIoFault. }
    now rewrite scalar_bare_load_chunk_fault_address in Hsource.
  - exact (proj2 (scalar_clint_w8_first_word_fault_routes pa sys source Hscope)).
Qed.
