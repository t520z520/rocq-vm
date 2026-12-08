(** * Exact source result and bus transactions for aligned CLINT stores *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions decidable.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MemComposition ScalarAccessPaging
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintAlignedRejectedStoreSource
  ScalarAccessBoardExactPmaRoutedDeviceStoreWidthRound.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_clint_aperture_aligned_store pa w (source : word64) cs priv tlb sys :
  let eff := effective_priv cs priv AccStore in
  let bytes := word_to_le_bytes w source in
  let data := le_bytes_to_word64 bytes in
  let off := bv_unsigned pa - 0x02000000 in
  let register := sail_clint_register_width 0xC0000 off w in
  let result := if pmp_check (csr_pmp cs) eff pa w AccStore then
    match register with
    | Some _ => StoreOk [] tlb
    | None => StoreFault ExcStoreAccessFault pa [] tlb
    end
    else StoreFault ExcStoreAccessFault pa [] tlb in
  let txns := if pmp_check (csr_pmp cs) eff pa w AccStore then
    [(BusStore pa w data, match register with Some _ => BusOk (Z_to_bv 64 0) | None => BusFault end)]
    else [] in
  let sys' := if pmp_check (csr_pmp cs) eff pa w AccStore then
    match register with
    | Some native => scalar_source_clint_update sys (clint_write_reg 1 (sys_clint sys) off native data)
    | None => sys
    end
    else sys in
  scalar_clint_window pa (width_bytes_Z w) ->
  is_aligned pa w = true ->
  translation_active cs eff = false ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb pa w bytes txns result /\
  bus_txns_step (bus_route_step board (MasterHart 0)) txns sys sys'.
Proof.
  intros eff bytes data off register result txns sys' Hwindow Halign Hbare.
  assert (Hrem : Z.rem (bv_unsigned pa) (width_bytes_Z w) = 0).
  { rewrite Z.rem_mod_nonneg.
    - unfold is_aligned in Halign. exact (bool_decide_eq_true_1 _ Halign).
    - pose proof (bv_unsigned_in_range 64 pa); lia.
    - destruct w; cbv [width_bytes_Z width_bytes]; lia. }
  unfold result, txns, sys'.
  destruct (pmp_check (csr_pmp cs) eff pa w AccStore) eqn:Hallow.
  - destruct register as [native |] eqn:Hregister.
    + split.
      * assert (Hpma : pma_check_access cfg pa w AccStore false false = Some pma_mmio_attrs).
        { apply scalar_clint_window_pma; [|exact Hwindow|now right].
          destruct w; cbv [width_bytes_Z width_bytes]; lia. }
        unfold store_scalar_using. rewrite Halign, andb_false_r, (split_access_chunks_aligned pa w Hrem).
        change (store_chunks_using translate_addr_direct cfg cs priv [] tlb [(pa, w)] bytes
          ([(BusStore pa w data, BusOk (Z_to_bv 64 0))] ++ []) (StoreOk [] tlb)).
        eapply StoreChunks_Step; [|constructor]. cbv zeta.
        rewrite firstn_all2 by (unfold bytes; rewrite length_word_to_le_bytes; apply Nat.le_refl).
        change (store_chunk_using translate_addr_direct cfg cs priv [] tlb pa w bytes
          ([] ++ [(BusStore pa w data, BusOk (Z_to_bv 64 0))]) (StoreOk [] tlb)).
        eapply StoreChunk_IoOk with (pa := pa) (attrs := pma_mmio_attrs).
        -- now apply TransDirect_Bare.
        -- exact Hallow.
        -- exact Hpma.
        -- reflexivity.
        -- reflexivity.
      * destruct sys as [harts rom ram clint plic uart blk sig].
        econstructor; [eapply Route_CLINT|constructor].
        -- change (range_contains 0x02000000 0xC0000 pa w = true).
           apply bool_decide_true. exact Hwindow.
        -- change (sail_clint_transaction 0x02000000 0xC0000 (BusStore pa w data) clint =
             (BusOk (Z_to_bv 64 0), clint_write_reg 1 clint off native data)).
           change ((match register with
             | Some width => (BusOk (Z_to_bv 64 0), clint_write_reg 1 clint off width data)
             | None => (BusFault, clint)
             end) = (BusOk (Z_to_bv 64 0), clint_write_reg 1 clint off native data)).
           now rewrite Hregister.
    + exact (scalar_exact_board_clint_native_window_source_store_fault pa w source cs priv tlb sys
        Hregister Hwindow Hrem Hbare Hallow).
  - split; [|constructor].
    unfold store_scalar_using. rewrite Halign, andb_false_r, (split_access_chunks_aligned pa w Hrem).
    apply StoreChunks_Fault. cbv zeta.
    eapply StoreChunk_PmpPmaFault with (pa := pa).
    + now apply TransDirect_Bare.
    + now left.
Qed.
