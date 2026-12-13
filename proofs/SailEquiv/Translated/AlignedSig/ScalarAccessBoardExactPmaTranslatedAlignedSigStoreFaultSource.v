(** * PMA priority and the exact device suffix of aligned translated SIG stores *)
From Stdlib Require Import List ZArith Lia Bool.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge BoardMmioTrace RamChunks MemComposition
  ScalarAccessAlignedSource ScalarAccessSourceBoardMacro ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreDeviceFault.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition pa := scalar_board_sig_version_write_pa_focused.

Theorem scalar_exact_board_translated_aligned_sig_store_fault_source
    va w (source : word64) cs priv tlb tlb' walk sys :
  let eff := effective_priv cs priv AccStore in
  let value := le_bytes_to_word64 (word_to_le_bytes w source) in
  let suffix := if pmp_check (csr_pmp cs) eff pa w AccStore
    then [(BusStore pa w value, BusFault)] else [] in
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  (pmp_check (csr_pmp cs) eff pa w AccStore = false \/ w <> W4) ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w source)
    (walk ++ suffix) (StoreFault ExcStoreAccessFault va [] tlb') /\
  bus_txns_step (bus_route_step board (MasterHart 0)) (walk ++ suffix) sys sys /\
  board_mmio_trace board (walk ++ suffix) =
    if pmp_check (csr_pmp cs) eff pa w AccStore
    then [(BusStore pa w (mmio_store_word w value), BusFault)] else [].
Proof.
  intros eff value suffix Halign Htranslate Hwalk Hsingle Hfault.
  change (pmp_check (csr_pmp cs) eff pa w AccStore = false \/ w <> W4) in Hfault.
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
    + assert (Hpma : pma_check_access cfg pa w AccStore false false = Some pma_mmio_attrs).
      { destruct w; reflexivity. }
      apply StoreChunks_Fault. cbv zeta.
      rewrite firstn_all2 by (rewrite length_word_to_le_bytes; reflexivity).
      exact (StoreChunk_IoBusFault translate_addr_direct cfg cs priv [] tlb va w
        (word_to_le_bytes w source) walk pa tlb' pma_mmio_attrs
        Htranslate Hallow Hpma eq_refl eq_refl).
    + rewrite app_nil_r. apply StoreChunks_Fault.
      eapply StoreChunk_PmpPmaFault; [exact Htranslate|left; exact Hallow].
  - split.
    + eapply bus_txns_step_append; [exact Hroute_walk|].
      unfold suffix. destruct (pmp_check (csr_pmp cs) eff pa w AccStore) eqn:Hallow.
      * apply scalar_exact_board_sig_version_rejected_store_route.
        destruct Hfault as [Hdenied | Hwidth]; [discriminate Hdenied | exact Hwidth].
      * constructor.
    + transitivity (board_mmio_trace board suffix); [exact Hprojection|].
      unfold suffix. destruct (pmp_check (csr_pmp cs) eff pa w AccStore) eqn:Hallow; [|reflexivity].
      assert (Hdevice : board_device_request board (BusStore pa w value) = true).
      { destruct w; reflexivity. }
      change (board_mmio_transaction board (BusStore pa w value, BusFault) ++ [] =
        [(BusStore pa w (mmio_store_word w value), BusFault)]).
      unfold board_mmio_transaction. rewrite Hdevice. reflexivity.
Qed.
