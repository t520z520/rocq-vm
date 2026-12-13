(** * Exact walk and empty device projection for translated aligned store denial *)
From Stdlib Require Import List ZArith Bool.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace RamChunks MemComposition
  ScalarAccessAlignedSource ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaTranslatedMmioProjection.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_translated_aligned_store_pmp_denied_source
    va pa w (source : word64) cs priv tlb tlb' walk sys :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa w AccStore = false ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va w
    (word_to_le_bytes w source) walk (StoreFault ExcStoreAccessFault va [] tlb') /\
  bus_txns_step (bus_route_step board (MasterHart 0)) walk sys sys /\
  board_mmio_trace board walk = [].
Proof.
  intros board cfg Halign Htranslate Hwalk Hsingle Hdenied.
  assert (Hsplit : split_access_chunks va w = [(va, w)]).
  { apply split_access_chunks_aligned.
    now apply ScalarAccessAlignedSource.scalar_aligned_remainder. }
  split.
  - unfold store_scalar_using. rewrite Halign, andb_false_r, Hsplit.
    apply StoreChunks_Fault.
    eapply StoreChunk_PmpPmaFault; [exact Htranslate|left; exact Hdenied].
  - split.
    + exact (scalar_exact_board_data_walk_routes cs priv tlb tlb' va pa AccStore
        walk sys Hsingle Htranslate Hwalk).
    + pose proof (scalar_exact_board_translated_data_mmio_suffix
        cs priv tlb tlb' va pa AccStore walk [] (sys_ram sys) Htranslate Hwalk) as Hprojection.
      now rewrite app_nil_r in Hprojection.
Qed.
