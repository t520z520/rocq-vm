(** * Successful misaligned RAM stores with one virtual fragment at exact PMA *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan ScalarAccessWriteRangeSource
  ScalarAccessVirtualRamStore ScalarAccessMisalignedRam ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaRam.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_single_fragment_misaligned_ram_store
    ram_size cs priv tlb tlb' s translated rom ram va pa w
    (value : mword (8 * width_bytes_Z w)) ai walk paging_trace translate_trace :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let eff := effective_priv cs priv AccStore in
  let paged := translation_active cs eff in
  let len := width_bytes w in
  let bytes := bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned value) in
  let buffer := sbuf_enqueue_bytes_aux pa bytes in
  let final_ram := mem_write_bytes ram pa bytes in
  0 < ram_size <= 0x80000000 ->
  is_aligned va w = false ->
  scalar_virtual_ranges paged va w = [(va, len)] ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) paged (s, mem) paging_trace ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) translate_trace ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true ->
  exists trace,
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes walk
      (StoreOk buffer tlb') /\
    bus_txns_step bus (walk ++ scalar_drain_txns buffer) ram final_ram /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w) value (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Ok true) (translated, mkSailPhysicalMemory rom final_ram) trace.
Proof.
  intros board cfg handle mem bus eff paged len bytes buffer final_ram Hsize Hmisalign Hranges Hpriv Hpaging
    Hsource Hwalk Htranslate Htable Hhtif Hpmp Hlegal Hallowed Hrange.
  destruct (scalar_exact_board_ram_data_permissions ram_size translated pa w true Hsize Hrange Htable)
    as (Hpma & Hsail_pma & Hnowrap & Hclint & Hsig).
  destruct (scalar_virtual_ram_store_range_agrees board cfg translate_addr_direct cs priv tlb tlb'
    s translated rom ram va pa w value ai pma_ram_attrs walk paging_trace translate_trace
    Hpriv Hranges Hpaging Hsource Htranslate Hsail_pma Hpma eq_refl Hpmp Hlegal Hallowed
    Hrange Hnowrap Hhtif Hclint Hsig)
    as (before & physical & Hrange_run & Hdrain & Hvirtual).
  exists (before ++ paging_trace ++ translate_trace ++ physical).
  destruct (scalar_misaligned_virtual_ram_store_single board cfg translate_addr_direct cs priv tlb tlb'
    s translated rom ram final_ram va w ai value buffer walk
    (before ++ paging_trace ++ translate_trace ++ physical) eq_refl Hmisalign Hrange_run Hwalk Hdrain Hvirtual)
    as (Hstore & _ & _ & Hbus & Hrun).
  exact (conj Hstore (conj Hbus Hrun)).
Qed.
