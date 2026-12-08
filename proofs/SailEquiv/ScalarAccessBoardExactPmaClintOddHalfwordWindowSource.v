(** * Source odd-address halfwords that split into two byte requests across the CLINT window *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  ScalarAccessBoardClintWordLoadRoute ScalarAccessBoardExactPmaBareLoadDenial
  ScalarAccessBoardExactPmaClintNarrowWindowSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Definition scalar_clint_window_odd_halfword_access (pa : paddr) : Prop :=
  scalar_clint_window pa 2 /\ Z.rem (bv_unsigned pa) 2 = 1.

Lemma scalar_clint_window_odd_halfword_unaligned pa :
  scalar_clint_window_odd_halfword_access pa -> is_aligned pa W2 = false.
Proof.
  intros [_ Hodd]. unfold is_aligned. apply bool_decide_false.
  change (~ bv_unsigned pa mod 2 = 0).
  rewrite <- Z.rem_mod_nonneg by (pose proof (bv_unsigned_in_range 64 pa); lia).
  congruence.
Qed.

Lemma scalar_clint_window_odd_halfword_checks pa cs eff acc :
  scalar_clint_window_odd_halfword_access pa ->
  scalar_physical_checks cs eff acc pa 2 pma_mmio_attrs =
    [(pa, W1, pmp_check (csr_pmp cs) eff pa W1 acc);
     (bv_add_Z pa 1, W1, pmp_check (csr_pmp cs) eff (bv_add_Z pa 1) W1 acc)].
Proof.
  intro Hscope.
  pose proof (scalar_clint_window_odd_halfword_unaligned pa Hscope) as Hodd.
  unfold is_aligned in Hodd.
  change (bool_decide (bv_unsigned pa mod 2 = 0) = false) in Hodd.
  apply bool_decide_eq_false_1 in Hodd.
  assert (Hb : (bv_unsigned pa mod 2 =? 0) = false) by now apply Z.eqb_neq.
  assert (Hwidth : scalar_uniform_width pa 2%nat = W1).
  { unfold scalar_uniform_width; cbn beta zeta.
    change (2 mod 8 =? 0) with false. change (2 mod 4 =? 0) with false.
    change (2 mod 2 =? 0) with true.
    rewrite !Bool.andb_false_r, Hb. reflexivity. }
  assert (Hkind : scalar_aligned_odd_range pa 2%nat = false).
  { unfold scalar_aligned_odd_range. apply Bool.andb_false_r. }
  assert (Hzero : bv_add_Z pa 0 = pa).
  { apply bv_eq. rewrite bv_add_Z_unsigned, Z.add_0_r, bv_wrap_small
      by apply bv_unsigned_in_range. reflexivity. }
  unfold scalar_physical_checks. rewrite Hwidth, Hkind. cbn beta iota zeta.
  change ([(bv_add_Z pa 0, W1, pmp_check (csr_pmp cs) eff (bv_add_Z pa 0) W1 acc);
    (bv_add_Z pa 1, W1, pmp_check (csr_pmp cs) eff (bv_add_Z pa 1) W1 acc)] =
    [(pa, W1, pmp_check (csr_pmp cs) eff pa W1 acc);
     (bv_add_Z pa 1, W1, pmp_check (csr_pmp cs) eff (bv_add_Z pa 1) W1 acc)]).
  now rewrite Hzero.
Qed.

Theorem scalar_exact_board_clint_window_odd_halfword_source_load_fault pa cs priv tlb sys :
  let eff := effective_priv cs priv AccLoad in
  let txn := scalar_clint_window_load_fault_txn pa W1 in
  scalar_clint_window_odd_halfword_access pa ->
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff pa W1 AccLoad = true ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb pa W2
    [txn] (LoadFault ExcLoadAccessFault pa tlb) /\
  bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys.
Proof.
  intros eff txn Hscope Hbare Hallow. split.
  - unfold load_scalar_using. rewrite (scalar_clint_window_odd_halfword_unaligned _ Hscope).
    change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) pa W2)
      [txn] (LoadFault ExcLoadAccessFault pa tlb)).
    rewrite Hbare.
    assert (Hsource : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(pa, 2%nat)]
      ([] ++ [txn]) (LoadFault ExcLoadAccessFault (scalar_fault_address pa pa pa) tlb)).
    { eapply ScalarReadRangesAccessFault with (pa := pa) (attrs := pma_mmio_attrs).
      - now apply TransDirect_Bare.
      - apply scalar_clint_window_pma; [lia|exact (proj1 Hscope)|tauto].
      - now right.
      - change (scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa 2%nat pma_mmio_attrs)
          [txn] (inr pa)).
        rewrite (scalar_clint_window_odd_halfword_checks _ _ _ _ Hscope), Hallow.
        apply ScalarReadBusFault. }
    now rewrite scalar_bare_load_chunk_fault_address in Hsource.
  - apply scalar_clint_window_load_fault_route; [tauto|].
    destruct Hscope as [[Hlo Hhi] _]. split; unfold width_bytes_Z, width_bytes; lia.
Qed.

Theorem scalar_exact_board_clint_window_odd_halfword_source_store_fault pa (source : word64) cs priv tlb sys :
  let eff := effective_priv cs priv AccStore in
  let txn := scalar_clint_window_store_fault_txn pa W1 source in
  scalar_clint_window_odd_halfword_access pa ->
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff pa W1 AccStore = true ->
  pmp_check (csr_pmp cs) eff (bv_add_Z pa 1) W1 AccStore = true ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb pa W2 (word_to_le_bytes W2 source)
    [txn] (StoreFault ExcStoreAccessFault pa [] tlb) /\
  bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys.
Proof.
  intros eff txn Hscope Hbare Hallow_lo Hallow_hi. split.
  - pose proof (scalar_clint_window_odd_halfword_unaligned _ Hscope) as Halign.
    unfold store_scalar_using. rewrite Halign.
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) pa W2)
      (word_to_le_bytes W2 source) [txn] (StoreFault ExcStoreAccessFault pa [] tlb)).
    rewrite Hbare.
    assert (Hchecks : scalar_physical_checks cs eff AccStore pa 2 pma_mmio_attrs =
      [(pa, W1, pmp_check (csr_pmp cs) eff pa W1 AccStore);
       (bv_add_Z pa 1, W1, pmp_check (csr_pmp cs) eff (bv_add_Z pa 1) W1 AccStore)]).
    { exact (scalar_clint_window_odd_halfword_checks pa cs eff AccStore Hscope). }
    assert (Hstore : scalar_write_ranges translate_addr_direct cfg cs priv [] tlb [(pa, 2%nat)]
      (word_to_le_bytes W2 source) ([] ++ [txn])
      (StoreFault ExcStoreAccessFault (scalar_fault_address pa pa pa) [] tlb)).
    { eapply ScalarWriteRangesBusFault with (pa := pa) (attrs := pma_mmio_attrs)
        (ts1 := []) (ts2 := [txn]).
      - now apply TransDirect_Bare.
      - apply scalar_clint_window_pma; [lia|exact (proj1 Hscope)|tauto].
      - cbv zeta. fold eff. rewrite Hchecks, Hallow_lo, Hallow_hi.
        reflexivity.
      - cbv zeta. fold eff. rewrite Hchecks, Hallow_lo, Hallow_hi.
        exists (Some pa), [txn]. split; [|split; reflexivity].
        replace (firstn 2 (word_to_le_bytes W2 source)) with (word_to_le_bytes W2 source).
        + unfold txn, scalar_clint_window_store_fault_txn.
          change (word_to_le_bytes W1 source) with
            (firstn 1 (word_to_le_bytes W2 source)).
          apply ScalarWriteIoFault.
        + symmetry. apply firstn_all2. rewrite length_word_to_le_bytes. reflexivity. }
    now rewrite scalar_bare_load_chunk_fault_address in Hstore.
  - apply scalar_clint_window_store_fault_route; [tauto|].
    destruct Hscope as [[Hlo Hhi] _]. split; unfold width_bytes_Z, width_bytes; lia.
Qed.
