(** * Exact source dispatch for a translated aligned store anywhere in the SIG aperture *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace RamChunks
  ScalarAccessExecuteStore ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaSigStoreDecode ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaTranslatedAlignedStorePmpDeniedSource
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreFromWalk
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreSource
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreTotalSource
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_translated_aligned_sig_store_total_source
    va pa w (source : word64) cs priv tlb tlb' walk sys :
  let payload := scalar_store_payload W4 source in
  let value := le_bytes_to_word64 (word_to_le_bytes w source) in
  let allowed := pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa w AccStore in
  let target := scalar_sig_native_store_target pa w in
  let update := if allowed then
    match target with
    | ScalarSigVersion => Some (sys_sig sys)
    | ScalarSigPlatform => sail_sig_platform_write (sys_sig sys) (zext64 payload)
    | ScalarSigRejected => None
    end else None in
  let result := match update with
    | Some _ => StoreOk [] tlb'
    | None => StoreFault ExcStoreAccessFault va [] tlb'
    end in
  let response := match update with Some _ => BusOk (Z_to_bv 64 0) | None => BusFault end in
  let data := match target with ScalarSigRejected => value | _ => zext64 payload end in
  let suffix := if allowed then [(BusStore pa w data, response)] else [] in
  let projected := if allowed then [(BusStore pa w
    (match target with ScalarSigRejected => mmio_store_word w value | _ => zext64 payload end),
    response)] else [] in
  let post := match update with
    | Some sig => BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
        (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) sig
    | None => sys
    end in
  is_aligned va w = true ->
  range_contains sail_sig_base sail_sig_size pa w = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va w
    (word_to_le_bytes w source) (walk ++ suffix) result /\
  bus_txns_step (bus_route_step board (MasterHart 0)) (walk ++ suffix) sys post /\
  board_mmio_trace board (walk ++ suffix) = projected.
Proof.
  cbv zeta.
  intros Hva Hrange Htranslation Hwalk Hsingle.
  destruct (pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa w AccStore) eqn:Hallow.
  2: { rewrite app_nil_r.
    exact (scalar_exact_board_translated_aligned_store_pmp_denied_source
      va pa w source cs priv tlb tlb' walk sys Hva Htranslation Hwalk Hsingle Hallow). }
  destruct (scalar_sig_native_store_target pa w) eqn:Htarget.
  - apply scalar_sig_native_store_version in Htarget. destruct Htarget as [-> ->].
    split.
    { exact (scalar_exact_board_translated_aligned_sig_store_source va source cs priv tlb tlb'
        walk Hva Htranslation Hallow). }
    replace (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint sys)
       (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)) with sys by (destruct sys; reflexivity).
    apply scalar_sail_board_sig_version_store_route_append_focused.
    + pose proof (scalar_direct_success_translation_load_store_trace cfg cs tlb priv AccStore
        va walk scalar_board_sig_version_write_pa_focused tlb' Htranslation) as Hsuccessful.
      pose proof (scalar_successful_ram_transactions_routable board walk (sys_ram sys) (sys_ram sys)
        Hsuccessful Hwalk) as Hrequests.
      eapply Forall_impl; [|exact Hrequests]. intros txn Hrequest. exact (proj1 Hrequest).
    + exact (scalar_exact_board_data_walk_routes cs priv tlb tlb' va
        scalar_board_sig_version_write_pa_focused AccStore walk sys Hsingle Htranslation Hwalk).
  - apply scalar_sig_native_store_platform in Htarget. destruct Htarget as [-> ->].
    exact (scalar_exact_board_translated_aligned_sig_platform_store_source
      va source cs priv tlb tlb' walk sys Hva Htranslation Hwalk Hsingle Hallow).
  - pose proof (scalar_exact_board_translated_aligned_sig_store_device_fault_source
      va pa w source cs priv tlb tlb' walk sys Hva Hrange Htranslation Hwalk Hsingle Htarget) as Hcase.
    cbv zeta in Hcase. now rewrite Hallow in Hcase.
Qed.
