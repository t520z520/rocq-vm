(** * Exact source denial of aligned byte and halfword accesses in the CLINT window *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MemComposition.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Definition scalar_clint_window (pa : paddr) (len : Z) : Prop :=
  0x02000000 <= bv_unsigned pa /\ bv_unsigned pa + len <= 0x020C0000.

Definition scalar_clint_window_load_fault_txn pa w : BusTxn :=
  (BusLoad pa w RData, BusFault).

Definition scalar_clint_window_store_fault_txn pa w (source : word64) : BusTxn :=
  (BusStore pa w (le_bytes_to_word64 (word_to_le_bytes w source)), BusFault).

Lemma scalar_clint_window_pma pa len acc :
  0 < len -> scalar_clint_window pa len ->
  (acc = AccLoad \/ acc = AccStore) ->
  pma_check_range cfg pa len acc false false = Some pma_mmio_attrs.
Proof.
  intros Hlen Hrange Hacc.
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936). unfold scalar_clint_window in Hrange. lia. }
  assert (Hsig : pma_region_contains
    (mkPMARegion (Z_to_bv 64 sail_sig_base) sail_sig_size pma_mmio_attrs) pa len = false).
  { apply bool_decide_false. change (~ (0x0C000000 <= bv_unsigned pa /\
      bv_unsigned pa + len <= 0x0C000020)). unfold scalar_clint_window in Hrange. lia. }
  assert (Hrom : pma_region_contains
    (mkPMARegion (Z_to_bv 64 0x1000) 0x1000 pma_rom_attrs) pa len = false).
  { apply bool_decide_false. change (~ (0x1000 <= bv_unsigned pa /\
      bv_unsigned pa + len <= 0x2000)). unfold scalar_clint_window in Hrange. lia. }
  assert (Hclint : pma_region_contains
    (mkPMARegion (Z_to_bv 64 0x02000000) 0xC0000 pma_mmio_attrs) pa len = true).
  { apply bool_decide_true. exact Hrange. }
  unfold pma_check_range. rewrite Hvalid. cbn beta iota zeta.
  cbn [cfg board board_to_platform_cfg sail_rva20s64_board_config cfg_regions lookup_pma
    vb_sail_profile vb_rom_base vb_rom_size vb_clint_base vb_clint_size app].
  rewrite Hsig.
  cbn [lookup_pma]. rewrite Hrom. cbn [lookup_pma]. rewrite Hclint.
  now destruct Hacc as [-> | ->].
Qed.

Lemma scalar_clint_window_narrow_register_denied (pa : paddr) w :
  w = W1 \/ w = W2 ->
  sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w = None.
Proof.
  intros [-> | ->]; unfold sail_clint_register_width;
    destruct (bool_decide _); try reflexivity;
    destruct (bv_unsigned pa - 0x02000000) as [|p|p]; try reflexivity.
  all: repeat first [reflexivity | destruct p as [p|p|]].
Qed.

Lemma scalar_clint_window_aligned (pa : paddr) w :
  Z.rem (bv_unsigned pa) (width_bytes_Z w) = 0 ->
  is_aligned pa w = true.
Proof.
  intro Hrem. unfold is_aligned. apply bool_decide_true.
  rewrite <- Z.rem_mod_nonneg; [exact Hrem|pose proof (bv_unsigned_in_range 64 pa); lia|].
  destruct w; cbv [width_bytes_Z width_bytes]; lia.
Qed.

Lemma scalar_clint_window_load_fault_route pa w sys :
  w = W1 \/ w = W2 -> scalar_clint_window pa (width_bytes_Z w) ->
  bus_txns_step (bus_route_step board (MasterHart 0))
    [scalar_clint_window_load_fault_txn pa w] sys sys.
Proof.
  intros Hwidth Hrange. destruct sys as [harts rom ram clint plic uart blk sig].
  econstructor; [eapply Route_CLINT|constructor].
  - change (range_contains 0x02000000 0xC0000 pa w = true).
    apply bool_decide_true. exact Hrange.
  - change (sail_clint_transaction 0x02000000 0xC0000 (BusLoad pa w RData) clint = (BusFault, clint)).
    unfold sail_clint_transaction.
    now rewrite scalar_clint_window_narrow_register_denied by exact Hwidth.
Qed.

Lemma scalar_clint_window_store_fault_route pa w (source : word64) sys :
  w = W1 \/ w = W2 -> scalar_clint_window pa (width_bytes_Z w) ->
  bus_txns_step (bus_route_step board (MasterHart 0))
    [scalar_clint_window_store_fault_txn pa w source] sys sys.
Proof.
  intros Hwidth Hrange. destruct sys as [harts rom ram clint plic uart blk sig].
  econstructor; [eapply Route_CLINT|constructor].
  - change (range_contains 0x02000000 0xC0000 pa w = true).
    apply bool_decide_true. exact Hrange.
  - change (sail_clint_transaction 0x02000000 0xC0000
      (BusStore pa w (le_bytes_to_word64 (word_to_le_bytes w source))) clint = (BusFault, clint)).
    unfold sail_clint_transaction.
    now rewrite scalar_clint_window_narrow_register_denied by exact Hwidth.
Qed.

Theorem scalar_exact_board_clint_narrow_window_source_load_fault pa w cs priv tlb sys :
  let eff := effective_priv cs priv AccLoad in
  let txn := scalar_clint_window_load_fault_txn pa w in
  w = W1 \/ w = W2 ->
  scalar_clint_window pa (width_bytes_Z w) ->
  Z.rem (bv_unsigned pa) (width_bytes_Z w) = 0 ->
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = true ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb pa w
    [txn] (LoadFault ExcLoadAccessFault pa tlb) /\
  bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys.
Proof.
  intros eff txn Hwidth Hrange Hrem Hbare Hallow. split.
  - assert (Halign : is_aligned pa w = true).
    { now apply scalar_clint_window_aligned. }
    pose proof (split_access_chunks_aligned pa w Hrem) as Hsplits.
    assert (Hpma : pma_check_access cfg pa w AccLoad false false = Some pma_mmio_attrs).
    { apply scalar_clint_window_pma; [|exact Hrange|tauto].
      destruct w; cbv [width_bytes_Z width_bytes]; lia. }
    unfold load_scalar_using. rewrite Halign, andb_false_r, Hsplits.
    apply LoadChunks_Fault.
    change (load_chunk_using translate_addr_direct cfg cs priv [] tlb pa w
      ([] ++ [(BusLoad pa w RData, BusFault)]) (LoadFault ExcLoadAccessFault pa tlb)).
    eapply LoadChunk_BusFault with (pa := pa) (attrs := pma_mmio_attrs).
    + now apply TransDirect_Bare.
    + exact Hallow.
    + exact Hpma.
    + now right.
  - now apply scalar_clint_window_load_fault_route.
Qed.

Theorem scalar_exact_board_clint_narrow_window_source_store_fault pa w (source : word64) cs priv tlb sys :
  let eff := effective_priv cs priv AccStore in
  let txn := scalar_clint_window_store_fault_txn pa w source in
  w = W1 \/ w = W2 ->
  scalar_clint_window pa (width_bytes_Z w) ->
  Z.rem (bv_unsigned pa) (width_bytes_Z w) = 0 ->
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb pa w (word_to_le_bytes w source)
    [txn] (StoreFault ExcStoreAccessFault pa [] tlb) /\
  bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys.
Proof.
  intros eff txn Hwidth Hrange Hrem Hbare Hallow. split.
  - assert (Halign : is_aligned pa w = true).
    { now apply scalar_clint_window_aligned. }
    pose proof (split_access_chunks_aligned pa w Hrem) as Hsplits.
    assert (Hpma : pma_check_access cfg pa w AccStore false false = Some pma_mmio_attrs).
    { apply scalar_clint_window_pma; [|exact Hrange|tauto].
      destruct w; cbv [width_bytes_Z width_bytes]; lia. }
    unfold store_scalar_using. rewrite Halign, andb_false_r, Hsplits.
    apply StoreChunks_Fault. cbn zeta.
    rewrite firstn_all2 by (rewrite length_word_to_le_bytes; apply Nat.le_refl).
    change (store_chunk_using translate_addr_direct cfg cs priv [] tlb pa w (word_to_le_bytes w source)
      ([] ++ [(BusStore pa w (le_bytes_to_word64 (word_to_le_bytes w source)), BusFault)]) (StoreFault ExcStoreAccessFault pa [] tlb)).
    eapply StoreChunk_IoBusFault with (pa := pa) (attrs := pma_mmio_attrs).
    + now apply TransDirect_Bare.
    + exact Hallow.
    + exact Hpma.
    + reflexivity.
    + reflexivity.
  - now apply scalar_clint_window_store_fault_route.
Qed.
