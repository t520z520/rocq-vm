(** * Source store fault at a rejected native-width CLINT register *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MemComposition
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Lemma scalar_clint_native_window_store_fault_route pa w (source : word64) sys :
  scalar_clint_native_register_rejected pa w -> scalar_clint_window pa (width_bytes_Z w) ->
  bus_txns_step (bus_route_step board (MasterHart 0))
    [scalar_clint_window_store_fault_txn pa w source] sys sys.
Proof.
  intros Hreject Hrange. destruct sys as [harts rom ram clint plic uart blk sig].
  econstructor; [eapply Route_CLINT|constructor].
  - change (range_contains 0x02000000 0xC0000 pa w = true).
    apply bool_decide_true. exact Hrange.
  - change (sail_clint_transaction 0x02000000 0xC0000
      (BusStore pa w (le_bytes_to_word64 (word_to_le_bytes w source))) clint = (BusFault, clint)).
    unfold sail_clint_transaction.
    unfold scalar_clint_native_register_rejected in Hreject.
    now rewrite Hreject.
Qed.

Theorem scalar_exact_board_clint_native_window_source_store_fault pa w (source : word64) cs priv tlb sys :
  let eff := effective_priv cs priv AccStore in
  let txn := scalar_clint_window_store_fault_txn pa w source in
  scalar_clint_native_register_rejected pa w ->
  scalar_clint_window pa (width_bytes_Z w) ->
  Z.rem (bv_unsigned pa) (width_bytes_Z w) = 0 ->
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb pa w (word_to_le_bytes w source)
    [txn] (StoreFault ExcStoreAccessFault pa [] tlb) /\
  bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys.
Proof.
  intros eff txn Hreject Hrange Hrem Hbare Hallow. split.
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
  - now apply scalar_clint_native_window_store_fault_route.
Qed.
