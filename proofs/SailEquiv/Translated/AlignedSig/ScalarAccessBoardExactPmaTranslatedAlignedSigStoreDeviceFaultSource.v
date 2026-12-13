(** * A decoder-rejected aligned translated SIG store produces a fault *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge BoardMmioTrace RamChunks MemComposition
  ScalarAccessAlignedSource ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaSigStoreDecode
  ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreDeviceFault.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Lemma scalar_exact_board_sig_store_aperture_pma pa w :
  range_contains sail_sig_base sail_sig_size pa w = true ->
  pma_check_access cfg pa w AccStore false false = Some pma_mmio_attrs.
Proof.
  intro Hrange.
  pose proof Hrange as Hbounds. unfold range_contains in Hbounds.
  apply bool_decide_eq_true in Hbounds.
  assert (Hwidth : 0 < width_bytes_Z w) by (destruct w; reflexivity).
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936).
    change (0x0C000000 <= bv_unsigned pa /\
      bv_unsigned pa + width_bytes_Z w <= 0x0C000020) in Hbounds.
    lia. }
  assert (Hregion : pma_region_contains
    (mkPMARegion (Z_to_bv 64 sail_sig_base) sail_sig_size pma_mmio_attrs)
    pa (width_bytes_Z w) = true) by exact Hrange.
  unfold pma_check_access, pma_check_range. rewrite Hvalid.
  cbn beta iota zeta.
  cbn [cfg board board_to_platform_cfg sail_rva20s64_board_config cfg_regions lookup_pma
    vb_sail_profile app].
  rewrite Hregion. reflexivity.
Qed.

Theorem scalar_exact_board_translated_aligned_sig_store_device_fault_source
    va pa w (source : word64) cs priv tlb tlb' walk sys :
  let eff := effective_priv cs priv AccStore in
  let value := le_bytes_to_word64 (word_to_le_bytes w source) in
  let suffix := if pmp_check (csr_pmp cs) eff pa w AccStore
    then [(BusStore pa w value, BusFault)] else [] in
  is_aligned va w = true ->
  range_contains sail_sig_base sail_sig_size pa w = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  scalar_sig_native_store_target pa w = ScalarSigRejected ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w source)
    (walk ++ suffix) (StoreFault ExcStoreAccessFault va [] tlb') /\
  bus_txns_step (bus_route_step board (MasterHart 0)) (walk ++ suffix) sys sys /\
  board_mmio_trace board (walk ++ suffix) =
    if pmp_check (csr_pmp cs) eff pa w AccStore
    then [(BusStore pa w (mmio_store_word w value), BusFault)] else [].
Proof.
  intros eff value suffix Halign Hrange Htranslate Hwalk Hsingle Hreject.
  pose proof (scalar_exact_board_sig_store_aperture_pma pa w Hrange) as Hpma.
  assert (Hsplit : split_access_chunks va w = [(va, w)]).
  { apply split_access_chunks_aligned.
    now apply ScalarAccessAlignedSource.scalar_aligned_remainder. }
  assert (Hroute_walk : bus_txns_step (bus_route_step board (MasterHart 0)) walk sys sys).
  { exact (scalar_exact_board_data_walk_routes cs priv tlb tlb' va pa AccStore
      walk sys Hsingle Htranslate Hwalk). }
  pose proof (scalar_exact_board_translated_data_mmio_suffix
    cs priv tlb tlb' va pa AccStore walk suffix (sys_ram sys) Htranslate Hwalk) as Hprojection.
  split.
  - unfold store_scalar_using. rewrite Halign, andb_false_r, Hsplit.
    unfold suffix. destruct (pmp_check (csr_pmp cs) eff pa w AccStore) eqn:Hallow.
    + apply StoreChunks_Fault. cbv zeta.
      rewrite firstn_all2 by (rewrite length_word_to_le_bytes; reflexivity).
      exact (StoreChunk_IoBusFault translate_addr_direct cfg cs priv [] tlb va w
        (word_to_le_bytes w source) walk pa tlb' pma_mmio_attrs
        Htranslate Hallow Hpma eq_refl eq_refl).
    + rewrite app_nil_r. apply StoreChunks_Fault.
      eapply StoreChunk_PmpPmaFault; [exact Htranslate|left; exact Hallow].
  - split.
    + eapply bus_txns_step_append; [exact Hroute_walk|].
      unfold suffix. destruct (pmp_check (csr_pmp cs) eff pa w AccStore) eqn:Hallow.
      * assert (Hrequest : req_in_sail_sig_range board (BusStore pa w value) = true) by exact Hrange.
        assert (Hdevice : bus_route_step board (MasterHart 0) (BusStore pa w value) sys BusFault sys).
        { destruct sys. eapply Route_SailSig; [exact Hrequest|].
          unfold sail_sig_bus_step. now rewrite scalar_sig_native_store_decoded, Hreject. }
        econstructor; [exact Hdevice|constructor].
      * constructor.
    + transitivity (board_mmio_trace board suffix); [exact Hprojection|].
      unfold suffix. destruct (pmp_check (csr_pmp cs) eff pa w AccStore) eqn:Hallow; [|reflexivity].
      assert (Hdevice : board_device_request board (BusStore pa w value) = true).
      { assert (Hrequest : req_in_sail_sig_range board (BusStore pa w value) = true) by exact Hrange.
        unfold board_device_request. now rewrite Hrequest. }
      change (board_mmio_transaction board (BusStore pa w value, BusFault) ++ [] =
        [(BusStore pa w (mmio_store_word w value), BusFault)]).
      unfold board_mmio_transaction. rewrite Hdevice. reflexivity.
Qed.
