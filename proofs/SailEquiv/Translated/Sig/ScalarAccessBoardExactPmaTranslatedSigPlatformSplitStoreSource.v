(** * A platform SIG word write may update the signals before the next word faults *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import RamChunks BoardMmioTrace ScalarAccessFaultAddress
  ScalarAccessExecuteStore ScalarAccessBoardDeviceWordPayload
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessBoardExactPmaSigStoreDecode
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStore
  ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaTranslatedSigMisalignedStoreGeometry
  ScalarAccessBoardExactPmaBareDeviceStoreWidth.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition pa := scalar_board_sig_platform_write_pa_focused.
Local Definition high := bv_add_Z pa 4.

Theorem scalar_exact_board_translated_sig_platform_split_store_source
    va (source : word64) cs priv tlb tlb' walk sys :
  let eff := effective_priv cs priv AccStore in
  let value := zext64 (scalar_store_payload W4 source) in
  let value_high := le_bytes_to_word64 (skipn 4 (word_to_le_bytes W8 source)) in
  let update := sail_sig_platform_write (sys_sig sys) value in
  let response := match update with Some _ => BusOk (Z_to_bv 64 0) | None => BusFault end in
  let high_txn := (BusStore high W4 value_high, BusFault) in
  let suffix := (BusStore pa W4 value, response) ::
    match update with Some _ => [high_txn] | None => [] end in
  let post := match update with
    | Some sig => BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
        (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) sig
    | None => sys
    end in
  let fault := match update with Some _ => bv_add_Z va 4 | None => va end in
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  pmp_check (csr_pmp cs) eff high W4 AccStore = true ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 (word_to_le_bytes W8 source)
    (walk ++ suffix) (StoreFault ExcStoreAccessFault fault [] tlb') /\
  bus_txns_step bus (walk ++ suffix) sys post /\
  board_mmio_trace board (walk ++ suffix) =
    (BusStore pa W4 value, response) ::
    match update with Some _ => [(BusStore high W4 (mmio_store_word W4 value_high), BusFault)] | None => [] end.
Proof.
  intros eff value value_high update response high_txn suffix post fault Htranslation Hwalk Hsingle Hlow Hhigh.
  pose proof (scalar_exact_board_translated_store_alignment_eq cs priv tlb va walk pa tlb' W8 Htranslation)
    as Halign_eq.
  assert (Halign : is_aligned va W8 = false) by (rewrite <- Halign_eq; reflexivity).
  pose proof (scalar_translated_sig_aperture_store_single_virtual_range cfg cs priv tlb va walk pa tlb'
    W8 (translation_active cs eff) Htranslation eq_refl) as Hplan.
  assert (Hchecks : scalar_physical_checks cs eff AccStore pa (width_bytes W8) pma_mmio_attrs =
    [(pa, W4, true); (high, W4, true)]).
  { change ([(bv_add_Z pa 0, W4, pmp_check (csr_pmp cs) eff (bv_add_Z pa 0) W4 AccStore);
        (high, W4, pmp_check (csr_pmp cs) eff high W4 AccStore)] =
      [(pa, W4, true); (high, W4, true)]).
    now rewrite bv_add_Z_0, Hlow, Hhigh. }
  assert (Hlo_bytes : value =
      le_bytes_to_word64 (firstn 4 (word_to_le_bytes W8 source))).
  { pose proof (scalar_source_device_w4_store_txn_agrees pa source) as Htxn.
    unfold scalar_source_device_store_txn in Htxn.
    pose proof (f_equal (fun t => match fst t with
      | BusStore _ _ data => data | _ => Z_to_bv 64 0 end) Htxn) as Hdata.
    symmetry. exact Hdata. }
  assert (Hhi_bytes : firstn 4 (skipn 4 (word_to_le_bytes W8 source)) =
    skipn 4 (word_to_le_bytes W8 source)).
  { apply firstn_all2. rewrite length_skipn, length_word_to_le_bytes. reflexivity. }
  assert (Hwhole : firstn 8 (word_to_le_bytes W8 source) = word_to_le_bytes W8 source).
  { apply firstn_all2. rewrite length_word_to_le_bytes. reflexivity. }
  assert (Hstep_low : sail_sig_transaction (BusStore pa W4 value) (sys_sig sys) =
    (response, sys_sig post)).
  { rewrite scalar_sig_native_store_decoded.
    change (scalar_sig_native_store_target pa W4) with ScalarSigPlatform.
    unfold response, post, update. destruct (sail_sig_platform_write (sys_sig sys) value); reflexivity. }
  assert (Hlow_bus : bus (BusStore pa W4 value) sys response post).
  { replace post with (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
      (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig post)).
    - eapply Route_SailSig; [reflexivity|exact Hstep_low].
    - unfold post. destruct update; [reflexivity|now destruct sys]. }
  assert (Hhigh_bus : bus (BusStore high W4 value_high) post BusFault post).
  { destruct post. eapply Route_SailSig; [reflexivity|].
    unfold sail_sig_bus_step. rewrite scalar_sig_native_store_decoded. reflexivity. }
  split.
  - unfold store_scalar_using. rewrite Halign.
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va W8)
      (word_to_le_bytes W8 source) (walk ++ suffix) (StoreFault ExcStoreAccessFault fault [] tlb')).
    rewrite Hplan.
    assert (Hfault : fault = scalar_fault_address va pa
      (match update with Some _ => high | None => pa end)).
    { unfold fault. destruct update; unfold scalar_fault_address.
      - change (bv_add_Z va 4 = bv_add_Z va 4). reflexivity.
      - now rewrite Z.sub_diag, bv_add_Z_0. }
    rewrite Hfault.
    eapply ScalarWriteRangesBusFault with (pa := pa) (attrs := pma_mmio_attrs)
      (ts1 := walk) (ts2 := suffix).
    + exact Htranslation.
    + reflexivity.
    + cbv zeta. fold eff. now rewrite Hchecks.
    + cbv zeta. fold eff. rewrite Hchecks.
      unfold scalar_write_range. cbv [pma_mmio_attrs pma_mem_type].
      exists (Some (match update with Some _ => high | None => pa end)), suffix.
      split; [|split; reflexivity].
      change (scalar_write_io_chunks [(pa, W4, true); (high, W4, true)]
        (firstn 8 (word_to_le_bytes W8 source)) suffix
        (Some (match update with Some _ => high | None => pa end))).
      rewrite Hwhole. unfold suffix, response.
      destruct update.
      * rewrite Hlo_bytes. apply ScalarWriteIoNext.
        unfold high_txn, value_high.
        replace (le_bytes_to_word64 (skipn 4 (word_to_le_bytes W8 source))) with
          (le_bytes_to_word64 (firstn 4 (skipn 4 (word_to_le_bytes W8 source))))
          by now rewrite Hhi_bytes.
        apply ScalarWriteIoFault.
      * rewrite Hlo_bytes. apply ScalarWriteIoFault.
  - split.
    + eapply bus_txns_step_append.
      { exact (scalar_exact_board_data_walk_routes cs priv tlb tlb' va pa AccStore
          walk sys Hsingle Htranslation Hwalk). }
      unfold suffix. econstructor; [exact Hlow_bus|].
      destruct update; [econstructor; [exact Hhigh_bus|constructor]|constructor].
    + transitivity (board_mmio_trace board suffix).
      { exact (scalar_exact_board_translated_data_mmio_suffix
          cs priv tlb tlb' va pa AccStore walk suffix (sys_ram sys) Htranslation Hwalk). }
      assert (Hproject_low : board_mmio_transaction board (BusStore pa W4 value, response) =
         [(BusStore pa W4 value, response)]).
      { assert (Hdevice : board_device_request board (BusStore pa W4 value) = true) by reflexivity.
        unfold board_mmio_transaction. rewrite Hdevice. unfold value.
        rewrite ScalarAccessBoardSigStoreRouteFocused.scalar_sig_store_word_w4_zext_focused.
        unfold response. destruct update; reflexivity. }
      assert (Hproject_high : board_mmio_transaction board high_txn =
        [(BusStore high W4 (mmio_store_word W4 value_high), BusFault)]) by reflexivity.
      unfold suffix, board_mmio_trace. cbn [flat_map]. rewrite Hproject_low.
      destruct update; [cbn [flat_map]; now rewrite Hproject_high|reflexivity].
Qed.
