(** * Source doubleword stores whose first CLINT byte or halfword is rejected *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  ScalarAccessBoardExactPmaCompressedClintWideLoadData
  ScalarAccessBoardExactPmaClintWordMisalignedLoadData
  ScalarAccessBoardExactPmaClintW8SubwordLoadSource ScalarAccessBoardExactPmaBareLoadDenial.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Definition scalar_clint_w8_subword_count offset : Z :=
  match offset with
  | ScalarClintWordPlusTwo => 4
  | ScalarClintWordOddOffset _ => 8
  end.

Definition scalar_clint_w8_subword_store_pmp_allowed cs eff pa offset : Prop :=
  let w := scalar_clint_word_misaligned_chunk_width offset in
  forall i, 0 <= i < scalar_clint_w8_subword_count offset ->
    pmp_check (csr_pmp cs) eff (bv_add_Z pa (i * width_bytes_Z w)) w AccStore = true.

Definition scalar_clint_w8_subword_store_fault_txn target upper offset (source : word64) : BusTxn :=
  let w := scalar_clint_word_misaligned_chunk_width offset in
  (BusStore (scalar_clint_w8_subword_load_addr target upper offset) w
    (le_bytes_to_word64 (firstn (width_bytes w) (word_to_le_bytes W8 source))), BusFault).

Local Ltac destruct_route target upper offset :=
  destruct upper; destruct offset as [|plus_three]; try destruct plus_three;
  destruct target as [timer|]; try destruct timer.

Lemma scalar_clint_w8_subword_store_pma target upper offset :
  pma_check_range cfg (scalar_clint_w8_subword_load_addr target upper offset) 8 AccStore false false =
    Some pma_mmio_attrs.
Proof. destruct_route target upper offset; reflexivity. Qed.

Theorem scalar_exact_board_clint_w8_subword_source_store_fault target upper offset (source : word64)
    cs priv tlb sys :
  let pa := scalar_clint_w8_subword_load_addr target upper offset in
  let txn := scalar_clint_w8_subword_store_fault_txn target upper offset source in
  let eff := effective_priv cs priv AccStore in
  translation_active cs eff = false ->
  scalar_clint_w8_subword_store_pmp_allowed cs eff pa offset ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8 (word_to_le_bytes W8 source)
    [txn] (StoreFault ExcStoreAccessFault pa [] tlb) /\
  bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys.
Proof.
  intros pa txn eff Hbare Hallow. split.
  - pose proof (scalar_clint_w8_subword_load_unaligned target upper offset) as Halign.
    change (is_aligned pa W8 = false) in Halign.
    unfold store_scalar_using. rewrite Halign.
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) pa W8)
      (word_to_le_bytes W8 source) [txn] (StoreFault ExcStoreAccessFault pa [] tlb)).
    rewrite Hbare.
    set (w := scalar_clint_word_misaligned_chunk_width offset).
    set (count := scalar_clint_w8_subword_count offset).
    set (chunk_addr := fun i : nat => bv_add_Z pa (Z.of_nat i * width_bytes_Z w)).
    assert (Hchecks : scalar_physical_checks cs eff AccStore pa 8%nat pma_mmio_attrs =
      map (fun i => (chunk_addr i, w, true)) (seq 0 (Z.to_nat count))).
    { transitivity (map (fun i =>
        (chunk_addr i, w, pmp_check (csr_pmp cs) eff (chunk_addr i) w AccStore))
        (seq 0 (Z.to_nat count))).
      - assert (Hwidth : scalar_uniform_width pa 8%nat = w).
        { unfold pa, w. destruct_route target upper offset; reflexivity. }
        assert (Hodd : scalar_aligned_odd_range pa 8%nat = false).
        { unfold scalar_aligned_odd_range.
          change (((bv_unsigned pa mod 8 =? 0) && false) = false).
          apply Bool.andb_false_r. }
        assert (Hnum : (8 / width_bytes w)%nat = Z.to_nat count).
        { unfold w, count. destruct offset; reflexivity. }
        unfold scalar_physical_checks. rewrite Hwidth, Hodd.
        cbn beta iota zeta. rewrite Hnum.
        apply map_ext. intro i.
        unfold chunk_addr, width_bytes_Z. rewrite Nat2Z.inj_mul. reflexivity.
      - apply map_ext_in. intros i Hi. apply in_seq in Hi.
        assert (Hcount : 0 <= count) by (unfold count; destruct offset; cbv [scalar_clint_w8_subword_count]; lia).
        assert (Hindex : 0 <= Z.of_nat i < count).
        { rewrite <- (Z2Nat.id count Hcount). lia. }
        pose proof (Hallow (Z.of_nat i) Hindex) as Hallowed.
        change (pmp_check (csr_pmp cs) eff (chunk_addr i) w AccStore = true) in Hallowed.
        cbn beta. now rewrite Hallowed. }
    assert (Hnone : scalar_first_denied (scalar_physical_checks cs eff AccStore pa 8%nat pma_mmio_attrs) = None).
    { rewrite Hchecks. generalize (seq 0 (Z.to_nat count)) as indices.
      intro indices. induction indices as [|i rest IH]; [reflexivity|exact IH]. }
    assert (Hstore : scalar_write_ranges translate_addr_direct cfg cs priv [] tlb [(pa, 8%nat)]
      (word_to_le_bytes W8 source) ([] ++ [txn])
      (StoreFault ExcStoreAccessFault (scalar_fault_address pa pa pa) [] tlb)).
    { eapply ScalarWriteRangesBusFault with (pa := pa) (attrs := pma_mmio_attrs)
        (ts1 := []) (ts2 := [txn]).
      - now apply TransDirect_Bare.
      - exact (scalar_clint_w8_subword_store_pma target upper offset).
      - exact Hnone.
      - change (scalar_write_range pma_mmio_attrs
          (scalar_physical_checks cs eff AccStore pa 8%nat pma_mmio_attrs) [] pa 8%nat
          (word_to_le_bytes W8 source) [txn] (Some pa, [])).
        rewrite Hchecks.
        assert (Hfirst : exists rest,
            map (fun i => (chunk_addr i, w, true)) (seq 0 (Z.to_nat count)) = (pa, w, true) :: rest).
        { assert (Hnum : (0 < Z.to_nat count)%nat).
          { unfold count. destruct offset; cbv [scalar_clint_w8_subword_count]; lia. }
          assert (Haddr0 : chunk_addr 0%nat = pa).
          { unfold chunk_addr. apply bv_eq. rewrite bv_add_Z_unsigned.
            change (bv_wrap 64 (bv_unsigned pa + 0) = bv_unsigned pa).
            rewrite Z.add_0_r. apply bv_wrap_small, bv_unsigned_in_range. }
          destruct (Z.to_nat count) as [|n]; [lia|].
          cbn [seq map]. rewrite Haddr0. eexists. reflexivity. }
        destruct Hfirst as (rest & Hfirst). rewrite Hfirst.
        exists (Some pa), [txn]. split; [|split; reflexivity].
        replace (firstn 8 (word_to_le_bytes W8 source)) with (word_to_le_bytes W8 source).
        + apply ScalarWriteIoFault.
        + symmetry. apply firstn_all2. rewrite length_word_to_le_bytes. reflexivity. }
    now rewrite scalar_bare_load_chunk_fault_address in Hstore.
  - destruct_route target upper offset; destruct sys.
    all: econstructor; [eapply Route_CLINT; reflexivity|constructor].
Qed.
