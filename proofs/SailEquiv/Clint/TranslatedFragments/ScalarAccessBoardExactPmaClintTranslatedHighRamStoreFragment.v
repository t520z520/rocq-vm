(** * A high RAM word after a translated CLINT low-word store *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan RamChunks
  ScalarAccessExecuteStore ScalarAccessVirtualWrite ScalarAccessTranslatedRamWrite
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaRamRange
  ScalarAccessBoardExactPmaTwoFragmentRamStore ScalarAccessBoardExactPmaBareDeviceStore
  ScalarAccessSourceGeometry.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem sail_clint_translated_high_ram_store_fragment
    cs priv tlb tlb' mid high rom ram (va : vaddr) (pa : paddr)
    (source : word64) ai walk ttrans :
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory rom ram in
  let bytes := skipn 4 (word_to_le_bytes W8 source) in
  let buffer := sbuf_enqueue_bytes_aux pa bytes in
  let ram' := mem_write_bytes ram pa bytes in
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
    (mid, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (high, mem) ttrans ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) high = scalar_exact_board_pma_regions 0x80000000 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) high = None ->
  R_pmp cs high ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa 4 pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa 4 = true ->
  exists trace,
    scalar_write_ranges translate_addr_direct cfg cs priv [] tlb [(va, 4%nat)] bytes walk (StoreOk buffer tlb') /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      (scalar_drain_txns buffer) ram ram' /\
    sail_run handle
      (Sail.translate_and_write_value (ST.Virtaddr va) 4
        (scalar_virtual_store_piece 8 (scalar_store_payload W8 source) 4 4)
        (ST.Store ST.Data) ai false false false)
      (mid, mem) (Values.Ok true) (high, mkSailPhysicalMemory rom ram') trace.
Proof.
  intros eff mem bytes buffer ram' Hpriv Hsource Htranslate Hregions Hhtif Hpmp Hlegal Hallow Hrange.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by (split; [reflexivity | apply Z.le_refl]).
  assert (Hlen : (1 <= 4 <= 8)%nat) by lia.
  destruct (scalar_exact_board_ram_range_permissions 0x80000000 high pa 4 true
    Hsize Hlen Hrange Hregions) as (Hpma & Hsail_pma & Hnowrap & Hclint & Hsig).
  set (value := scalar_virtual_store_piece 8 (scalar_store_payload W8 source) 4 4).
  assert (Hbytes : bv_to_little_endian 4 8 (bv_unsigned value) = bytes).
  { unfold value, bytes.
    rewrite scalar_device_store_payload_w8.
    exact (scalar_split_store_high_piece_bytes 8 4 source ltac:(lia)). }
  destruct (scalar_translated_ram_store_range_agrees board cfg translate_addr_direct
    cs priv tlb tlb' mid high rom ram va pa 4 value ai pma_ram_attrs walk ttrans
    Hlen Hpriv Hsource Htranslate Hsail_pma Hpma eq_refl Hpmp Hlegal Hallow Hrange Hnowrap
    Hhtif Hclint Hsig) as (writes & Hsource_range & Hdrain & Hwrite).
  change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb [(va, 4%nat)]
    (bv_to_little_endian 4 8 (bv_unsigned value)) walk
    (StoreOk (sbuf_enqueue_bytes_aux pa (bv_to_little_endian 4 8 (bv_unsigned value))) tlb')) in Hsource_range.
  change (bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    (scalar_drain_txns (sbuf_enqueue_bytes_aux pa (bv_to_little_endian 4 8 (bv_unsigned value))))
    ram (mem_write_bytes ram pa (bv_to_little_endian 4 8 (bv_unsigned value)))) in Hdrain.
  change (sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) 4 value
    (ST.Store ST.Data) ai false false false) (mid, mem) (Values.Ok true)
    (high, mkSailPhysicalMemory rom (mem_write_bytes ram pa (bv_to_little_endian 4 8 (bv_unsigned value))))
    (ttrans ++ writes)) in Hwrite.
  rewrite Hbytes in Hsource_range, Hdrain, Hwrite.
  exists (ttrans ++ writes). exact (conj Hsource_range (conj Hdrain Hwrite)).
Qed.
