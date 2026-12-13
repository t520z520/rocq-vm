(** * Exact source execution of an aligned translated store to SIG +4 *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace RamChunks MemComposition ScalarAccessAlignedSource
  ScalarAccessExecuteStore ScalarAccessSourceBoardMacro ScalarAccessBoardDeviceWordPayload
  ScalarAccessBoardExactPmaBareDeviceStoreWidth
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessBoardExactPmaSigStoreDecode ScalarAccessBoardExactPmaTranslatedMmioProjection.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition pa := scalar_board_sig_platform_write_pa_focused.

Theorem scalar_exact_board_translated_aligned_sig_platform_store_source
    va (source : word64) cs priv tlb tlb' walk sys :
  let value := zext64 (scalar_store_payload W4 source) in
  let update := sail_sig_platform_write (sys_sig sys) value in
  let result := match update with
    | Some _ => StoreOk [] tlb'
    | None => StoreFault ExcStoreAccessFault va [] tlb'
    end in
  let response := match update with Some _ => BusOk (Z_to_bv 64 0) | None => BusFault end in
  let post := match update with
    | Some sig => BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
        (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) sig
    | None => sys
    end in
  let txn := (BusStore pa W4 value, response) in
  is_aligned va W4 = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa W4 AccStore = true ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va W4 (word_to_le_bytes W4 source)
    (walk ++ [txn]) result /\
  bus_txns_step (bus_route_step board (MasterHart 0)) (walk ++ [txn]) sys post /\
  board_mmio_trace board (walk ++ [txn]) = [txn].
Proof.
  intros value update result response post txn Halign Htranslate Hwalk Hsingle Hallow.
  assert (Hsplit : split_access_chunks va W4 = [(va, W4)]).
  { apply split_access_chunks_aligned.
    now apply ScalarAccessAlignedSource.scalar_aligned_remainder. }
  assert (Hpayload : value = le_bytes_to_word64 (word_to_le_bytes W4 source)).
  { pose proof (scalar_source_device_w4_store_txn_agrees pa source) as Htxn.
    unfold scalar_source_device_store_txn in Htxn.
    pose proof (f_equal (fun t => match fst t with
      | BusStore _ _ data => data | _ => Z_to_bv 64 0 end) Htxn) as Hdata.
    symmetry. exact Hdata. }
  assert (Hpma : pma_check_access cfg pa W4 AccStore false false = Some pma_mmio_attrs)
    by reflexivity.
  pose proof (scalar_exact_board_data_walk_routes cs priv tlb tlb' va pa AccStore
    walk sys Hsingle Htranslate Hwalk) as Hroute_walk.
  assert (Hdevice : req_in_sail_sig_range board (BusStore pa W4 value) = true) by reflexivity.
  assert (Htransaction : sail_sig_transaction (BusStore pa W4 value) (sys_sig sys) =
    (response, sys_sig post)).
  { rewrite ScalarAccessBoardExactPmaSigStoreDecode.scalar_sig_native_store_decoded.
    assert (Htarget : ScalarAccessBoardExactPmaSigStoreDecode.scalar_sig_native_store_target pa W4 =
      ScalarAccessBoardExactPmaSigStoreDecode.ScalarSigPlatform) by reflexivity.
    rewrite Htarget. unfold response, post, update.
    destruct (sail_sig_platform_write (sys_sig sys) value); reflexivity. }
  split.
  - unfold store_scalar_using. rewrite Halign, andb_false_r, Hsplit.
    unfold result, txn, response. destruct update as [sig |].
    + rewrite <- (app_nil_r (walk ++ [(BusStore pa W4 value, BusOk (Z_to_bv 64 0))])).
      eapply StoreChunks_Step with (sbuf1 := []) (tlb1 := tlb')
        (txns1 := walk ++ [(BusStore pa W4 value, BusOk (Z_to_bv 64 0))]) (txns2 := []).
      * rewrite firstn_all2 by (rewrite length_word_to_le_bytes; reflexivity).
        change (store_chunk_using translate_addr_direct cfg cs priv [] tlb va W4
          (word_to_le_bytes W4 source)
          (walk ++ [(BusStore pa W4 value, BusOk (Z_to_bv 64 0))]) (StoreOk [] tlb')).
        rewrite Hpayload.
        exact (StoreChunk_IoOk translate_addr_direct cfg cs priv [] tlb va W4
          (word_to_le_bytes W4 source) walk pa tlb' pma_mmio_attrs (Z_to_bv 64 0)
          Htranslate Hallow Hpma eq_refl eq_refl).
      * constructor.
    + apply StoreChunks_Fault.
      rewrite firstn_all2 by (rewrite length_word_to_le_bytes; reflexivity).
      change (store_chunk_using translate_addr_direct cfg cs priv [] tlb va W4
        (word_to_le_bytes W4 source) (walk ++ [(BusStore pa W4 value, BusFault)])
        (StoreFault ExcStoreAccessFault va [] tlb')).
      rewrite Hpayload.
      exact (StoreChunk_IoBusFault translate_addr_direct cfg cs priv [] tlb va W4
        (word_to_le_bytes W4 source) walk pa tlb' pma_mmio_attrs Htranslate Hallow Hpma eq_refl eq_refl).
  - split.
    + eapply bus_txns_step_append; [exact Hroute_walk|].
      unfold txn. econstructor; [|constructor].
      replace post with (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
        (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig post)).
      * eapply Route_SailSig; assumption.
      * unfold post. destruct update; [reflexivity|now destruct sys].
    + transitivity (board_mmio_trace board [txn]).
      { exact (scalar_exact_board_translated_data_mmio_suffix cs priv tlb tlb' va pa AccStore
          walk [txn] (sys_ram sys) Htranslate Hwalk). }
      change (board_mmio_transaction board txn ++ [] = [txn]).
      unfold board_mmio_transaction, txn.
      assert (Hrequest : board_device_request board (BusStore pa W4 value) = true) by reflexivity.
      rewrite Hrequest. unfold value.
      rewrite ScalarAccessBoardSigStoreRouteFocused.scalar_sig_store_word_w4_zext_focused.
      unfold response. destruct update; reflexivity.
Qed.
