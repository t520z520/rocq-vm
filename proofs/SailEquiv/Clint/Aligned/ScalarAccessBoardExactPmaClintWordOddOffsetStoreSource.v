(** * Source word store faults one or three bytes past a configured CLINT word slot *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  ScalarAccessBoardClintWordLoadRoute ScalarAccessBoardExactPmaBareLoadDenial
  ScalarAccessBoardExactPmaClintWordOddOffsetLoadFault.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Definition scalar_clint_word_odd_offset_store_fault_txn target plus_three (source : word64) : BusTxn :=
  (BusStore (scalar_clint_word_odd_offset_addr target plus_three) W1
    (le_bytes_to_word64 (firstn 1 (word_to_le_bytes W4 source))), BusFault).

Lemma scalar_clint_word_odd_offset_store_checks target plus_three cs eff :
  let pa := scalar_clint_word_odd_offset_addr target plus_three in
  scalar_physical_checks cs eff AccStore pa 4 pma_mmio_attrs =
    [(pa, W1, pmp_check (csr_pmp cs) eff pa W1 AccStore);
     (bv_add_Z pa 1, W1, pmp_check (csr_pmp cs) eff (bv_add_Z pa 1) W1 AccStore);
     (bv_add_Z pa 2, W1, pmp_check (csr_pmp cs) eff (bv_add_Z pa 2) W1 AccStore);
     (bv_add_Z pa 3, W1, pmp_check (csr_pmp cs) eff (bv_add_Z pa 3) W1 AccStore)].
Proof.
  destruct plus_three, target as [|compare high]; try (destruct compare, high); reflexivity.
Qed.

Lemma scalar_clint_word_odd_offset_store_pma target plus_three :
  pma_check_range cfg (scalar_clint_word_odd_offset_addr target plus_three) 4 AccStore false false =
    Some pma_mmio_attrs.
Proof.
  destruct plus_three, target as [|compare high]; try (destruct compare, high); reflexivity.
Qed.

Theorem scalar_exact_board_clint_word_odd_offset_source_store_fault target plus_three (source : word64) cs priv tlb sys :
  let pa := scalar_clint_word_odd_offset_addr target plus_three in
  let eff := effective_priv cs priv AccStore in
  let txn := scalar_clint_word_odd_offset_store_fault_txn target plus_three source in
  translation_active cs eff = false ->
  (forall i, 0 <= i < 4 -> pmp_check (csr_pmp cs) eff (bv_add_Z pa i) W1 AccStore = true) ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb pa W4 (word_to_le_bytes W4 source)
    [txn] (StoreFault ExcStoreAccessFault pa [] tlb) /\
  bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys.
Proof.
  intros pa eff txn Hbare Hallow.
  assert (Hallow_lo : pmp_check (csr_pmp cs) eff pa W1 AccStore = true).
  { replace pa with (bv_add_Z pa 0) at 1.
    - apply Hallow. lia.
    - unfold pa. destruct plus_three, target as [|compare high];
        try (destruct compare, high); reflexivity. }
  split.
  - assert (Halign : is_aligned pa W4 = false).
    { unfold pa. destruct plus_three, target as [|compare high]; try (destruct compare, high); reflexivity. }
    unfold store_scalar_using. rewrite Halign.
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) pa W4)
      (word_to_le_bytes W4 source) [txn] (StoreFault ExcStoreAccessFault pa [] tlb)).
    rewrite Hbare.
    assert (Hchecks : scalar_physical_checks cs eff AccStore pa 4 pma_mmio_attrs =
      [(pa, W1, pmp_check (csr_pmp cs) eff pa W1 AccStore);
       (bv_add_Z pa 1, W1, pmp_check (csr_pmp cs) eff (bv_add_Z pa 1) W1 AccStore);
       (bv_add_Z pa 2, W1, pmp_check (csr_pmp cs) eff (bv_add_Z pa 2) W1 AccStore);
       (bv_add_Z pa 3, W1, pmp_check (csr_pmp cs) eff (bv_add_Z pa 3) W1 AccStore)]).
    { exact (scalar_clint_word_odd_offset_store_checks target plus_three cs eff). }
    assert (Hstore : scalar_write_ranges translate_addr_direct cfg cs priv [] tlb [(pa, 4%nat)]
      (word_to_le_bytes W4 source) ([] ++ [txn])
      (StoreFault ExcStoreAccessFault (scalar_fault_address pa pa pa) [] tlb)).
    { eapply ScalarWriteRangesBusFault with (pa := pa) (attrs := pma_mmio_attrs)
        (ts1 := []) (ts2 := [txn]).
      - now apply TransDirect_Bare.
      - exact (scalar_clint_word_odd_offset_store_pma target plus_three).
      - cbv zeta. fold eff. rewrite Hchecks, Hallow_lo, (Hallow 1 ltac:(lia)), (Hallow 2 ltac:(lia)), (Hallow 3 ltac:(lia)).
        reflexivity.
      - cbv zeta. fold eff. rewrite Hchecks, Hallow_lo, (Hallow 1 ltac:(lia)), (Hallow 2 ltac:(lia)), (Hallow 3 ltac:(lia)).
        exists (Some pa), [txn]. split; [|split; reflexivity].
        replace (firstn 4 (word_to_le_bytes W4 source)) with (word_to_le_bytes W4 source).
        + apply ScalarWriteIoFault.
        + symmetry. apply firstn_all2. rewrite length_word_to_le_bytes. reflexivity. }
    now rewrite scalar_bare_load_chunk_fault_address in Hstore.
  - destruct plus_three, target as [|compare high]; try (destruct compare, high); destruct sys.
    all: econstructor; [eapply Route_CLINT; reflexivity | constructor].
Qed.
