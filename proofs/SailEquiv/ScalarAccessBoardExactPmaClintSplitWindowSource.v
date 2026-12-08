(** * Source CLINT faults at the first byte or halfword of a split access *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaBareLoadDenial ScalarAccessBoardExactPmaClintNarrowWindowSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Definition scalar_clint_window_narrow_split pa w chunk : Prop :=
  (w = W2 \/ w = W4 \/ w = W8) /\
  (chunk = W1 \/ chunk = W2) /\
  scalar_clint_window pa (width_bytes_Z w) /\
  is_aligned pa w = false /\ scalar_uniform_width pa (width_bytes w) = chunk.

Definition scalar_clint_window_split_count w chunk : nat :=
  (width_bytes w / width_bytes chunk)%nat.

Lemma scalar_clint_window_narrow_split_count pa w chunk :
  scalar_clint_window_narrow_split pa w chunk ->
  (0 < scalar_clint_window_split_count w chunk)%nat.
Proof.
  intros ([-> | [-> | ->]] & [-> | ->] & _); vm_compute; lia.
Qed.

Lemma scalar_clint_window_split_native pa w :
  scalar_aligned_odd_range pa (width_bytes w) = false.
Proof. destruct w; unfold scalar_aligned_odd_range; apply Bool.andb_false_r. Qed.

Local Lemma scalar_clint_split_add_zero (pa : paddr) : bv_add_Z pa 0 = pa.
Proof.
  apply bv_eq. rewrite bv_add_Z_unsigned, Z.add_0_r.
  apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Lemma scalar_clint_window_split_checks pa w chunk cs eff acc :
  scalar_clint_window_narrow_split pa w chunk ->
  scalar_physical_checks cs eff acc pa (width_bytes w) pma_mmio_attrs =
    map (fun i =>
      let addr := bv_add_Z pa (Z.of_nat i * width_bytes_Z chunk) in
      (addr, chunk, pmp_check (csr_pmp cs) eff addr chunk acc))
      (seq 0 (scalar_clint_window_split_count w chunk)).
Proof.
  intros (_ & _ & _ & _ & Hwidth).
  unfold scalar_physical_checks, scalar_clint_window_split_count.
  rewrite scalar_clint_window_split_native, Hwidth.
  apply map_ext. intro i. unfold width_bytes_Z. now rewrite Nat2Z.inj_mul.
Qed.

Lemma scalar_clint_window_split_chunk_range pa w chunk i :
  scalar_clint_window_narrow_split pa w chunk ->
  0 <= i < Z.of_nat (scalar_clint_window_split_count w chunk) ->
  scalar_clint_window (bv_add_Z pa (i * width_bytes_Z chunk)) (width_bytes_Z chunk).
Proof.
  intros ([-> | [-> | ->]] & [-> | ->] & [Hlo Hhi] & _ & _) Hi.
  all: lazymatch type of Hi with
       | 0 <= ?index < ?n =>
           let count := eval vm_compute in n in
           change (0 <= index < count) in Hi
       end.
  all: lazymatch type of Hhi with
       | ?base + ?n <= _ =>
           let width := eval vm_compute in n in
           change (base + width <= 0x020C0000) in Hhi
       end.
  all: unfold scalar_clint_window; rewrite bv_add_Z_unsigned.
  all: lazymatch goal with
       | |- context [_ * width_bytes_Z ?chunk] =>
           let size := eval vm_compute in (width_bytes_Z chunk) in
           change (width_bytes_Z chunk) with size
       end.
  all: rewrite bv_wrap_small by
    (lazymatch goal with
     | |- 0 <= ?offset < _ => change (0 <= offset < 18446744073709551616); lia
     end).
  all: lia.
Qed.

Lemma scalar_clint_window_split_first_range pa w chunk :
  scalar_clint_window_narrow_split pa w chunk ->
  scalar_clint_window pa (width_bytes_Z chunk).
Proof.
  intro Hscope.
  pose proof (scalar_clint_window_narrow_split_count pa w chunk Hscope) as Hcount.
  pose proof (scalar_clint_window_split_chunk_range pa w chunk 0 Hscope ltac:(lia)) as Hrange.
  now rewrite Z.mul_0_l, scalar_clint_split_add_zero in Hrange.
Qed.

Local Lemma scalar_clint_window_split_prefix pa w chunk source :
  scalar_clint_window_narrow_split pa w chunk ->
  firstn (width_bytes chunk) (word_to_le_bytes w source) = word_to_le_bytes chunk source.
Proof. intros ([-> | [-> | ->]] & [-> | ->] & _); reflexivity. Qed.

Local Lemma scalar_clint_window_split_checks_allow pa w chunk cs eff :
  scalar_clint_window_narrow_split pa w chunk ->
  (forall i, 0 <= i < Z.of_nat (scalar_clint_window_split_count w chunk) ->
    pmp_check (csr_pmp cs) eff (bv_add_Z pa (i * width_bytes_Z chunk)) chunk AccStore = true) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa (width_bytes w) pma_mmio_attrs) = None.
Proof.
  intros Hscope Hallow. rewrite (scalar_clint_window_split_checks _ _ _ _ _ _ Hscope).
  match goal with
  | |- scalar_first_denied (map ?f ?indices) = None =>
      assert (Hall : Forall (fun i => (let '(_, _, allowed) := f i in allowed) = true) indices)
  end.
  { apply Forall_forall. intros i Hi.
    apply in_seq in Hi. cbn beta iota zeta. apply Hallow. lia. }
  induction Hall as [|i rest Hi _ IH]; cbn [map scalar_first_denied]; [reflexivity|].
  cbn beta iota zeta in Hi. now rewrite Hi.
Qed.

Theorem scalar_exact_board_clint_split_window_source_load_fault pa w chunk cs priv tlb sys :
  let eff := effective_priv cs priv AccLoad in
  let txn := scalar_clint_window_load_fault_txn pa chunk in
  scalar_clint_window_narrow_split pa w chunk ->
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff pa chunk AccLoad = true ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb pa w
    [txn] (LoadFault ExcLoadAccessFault pa tlb) /\
  bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys.
Proof.
  intros eff txn Hscope Hbare Hallow.
  pose proof Hscope as (_ & Hchunk & Hrange & Halign & _).
  split.
  - unfold load_scalar_using. rewrite Halign.
    change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) pa w)
      [txn] (LoadFault ExcLoadAccessFault pa tlb)).
    rewrite Hbare.
    assert (Hsource : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(pa, width_bytes w)]
      ([] ++ [txn]) (LoadFault ExcLoadAccessFault (scalar_fault_address pa pa pa) tlb)).
    { eapply ScalarReadRangesAccessFault with (pa := pa) (attrs := pma_mmio_attrs).
      - now apply TransDirect_Bare.
      - apply scalar_clint_window_pma; [|exact Hrange|tauto].
        destruct w; cbv [width_bytes_Z width_bytes]; lia.
      - now right.
      - change (scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa
          (width_bytes w) pma_mmio_attrs) [txn] (inr pa)).
        rewrite (scalar_clint_window_split_checks _ _ _ _ _ _ Hscope).
        pose proof (scalar_clint_window_narrow_split_count pa w chunk Hscope) as Hcount.
        destruct (scalar_clint_window_split_count w chunk) as [|n]; [lia|].
        cbn [seq map]. rewrite Z.mul_0_l, scalar_clint_split_add_zero, Hallow.
        apply ScalarReadBusFault. }
    now rewrite scalar_bare_load_chunk_fault_address in Hsource.
  - apply scalar_clint_window_load_fault_route; [exact Hchunk|].
    now apply (scalar_clint_window_split_first_range pa w).
Qed.

Theorem scalar_exact_board_clint_split_window_source_store_fault pa w chunk (source : word64) cs priv tlb sys :
  let eff := effective_priv cs priv AccStore in
  let txn := scalar_clint_window_store_fault_txn pa chunk source in
  scalar_clint_window_narrow_split pa w chunk ->
  translation_active cs eff = false ->
  (forall i, 0 <= i < Z.of_nat (scalar_clint_window_split_count w chunk) ->
    pmp_check (csr_pmp cs) eff (bv_add_Z pa (i * width_bytes_Z chunk)) chunk AccStore = true) ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb pa w (word_to_le_bytes w source)
    [txn] (StoreFault ExcStoreAccessFault pa [] tlb) /\
  bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys.
Proof.
  intros eff txn Hscope Hbare Hallow.
  pose proof Hscope as (_ & Hchunk & Hrange & Halign & _).
  pose proof (scalar_clint_window_narrow_split_count pa w chunk Hscope) as Hcount.
  pose proof (Hallow 0 ltac:(lia)) as Hfirst.
  rewrite Z.mul_0_l, scalar_clint_split_add_zero in Hfirst.
  split.
  - unfold store_scalar_using. rewrite Halign.
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) pa w)
      (word_to_le_bytes w source) [txn] (StoreFault ExcStoreAccessFault pa [] tlb)).
    rewrite Hbare.
    assert (Hsource : scalar_write_ranges translate_addr_direct cfg cs priv [] tlb [(pa, width_bytes w)]
      (word_to_le_bytes w source) ([] ++ [txn])
      (StoreFault ExcStoreAccessFault (scalar_fault_address pa pa pa) [] tlb)).
    { eapply ScalarWriteRangesBusFault with (pa := pa) (attrs := pma_mmio_attrs)
        (ts1 := []) (ts2 := [txn]).
      - now apply TransDirect_Bare.
      - apply scalar_clint_window_pma; [|exact Hrange|tauto].
        destruct w; cbv [width_bytes_Z width_bytes]; lia.
      - cbv zeta. fold eff.
        exact (scalar_clint_window_split_checks_allow pa w chunk cs eff Hscope Hallow).
      - cbv zeta. fold eff.
        rewrite (scalar_clint_window_split_checks _ _ _ _ _ _ Hscope).
        destruct (scalar_clint_window_split_count w chunk) as [|n]; [lia|].
        cbn [seq map]. rewrite Z.mul_0_l, scalar_clint_split_add_zero, Hfirst.
        exists (Some pa), [txn]. split; [|split; reflexivity].
        rewrite firstn_all2 by (rewrite length_word_to_le_bytes; lia).
        unfold txn, scalar_clint_window_store_fault_txn.
        rewrite <- (scalar_clint_window_split_prefix pa w chunk source Hscope).
        apply ScalarWriteIoFault. }
    now rewrite scalar_bare_load_chunk_fault_address in Hsource.
  - apply scalar_clint_window_store_fault_route; [exact Hchunk|].
    now apply (scalar_clint_window_split_first_range pa w).
Qed.
