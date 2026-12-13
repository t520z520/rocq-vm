(** * Concrete paired fetch for a raw FENCE.I word in bare RAM *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv
  PCBridge ClockBridge BareFetch RamChunks SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessBoardFetchPermissions ScalarAccessBootPma ScalarAccessFetchHalfPermissions
  ScalarAccessBareTranslation ScalarAccessPaging ScalarAccessPagedFetch
  ScalarAccessPagedFetchDirect Sv39EquivPmpScan ScalarAccessBoardBareFetch MemComposition
  ScalarAccessBoardFenceIRawNonCompressed.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_fencei_raw_bare_focus_fetch_match ram_size hid h sampled rom ram :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let high := bv_add_Z pc 2 in
  let word := ram_word32 ram pc in
  let tlb := hart_tlb h in
  let ic1 := icache_insert_half (hart_icache h) pc (ram_half ram pc) in
  let ic := icache_insert_half ic1 high (ram_half ram high) in
  let txns := [ram_read_txn ram RFetch (pc, W2); ram_read_txn ram RFetch (high, W2)] in
  let mem := mkSailPhysicalMemory rom ram in
  let effects := sail_scalar_physical_effects board in
  0 < ram_size <= 0x80000000 ->
  R_hart h sampled ->
  scalar_paging_registers (hart_csr h) (hart_priv h) sampled ->
  translation_active (hart_csr h) (hart_priv h) = false ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true ->
  pmp_check (csr_pmp (hart_csr h)) (hart_priv h) pc W4 AccFetch = true ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) sampled =
    sail_rva20s64_pma_regions ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) sampled = None ->
  decode32 word = Some I_FenceI ->
  fetch_instr_direct cfg h txns (FetchOk 4 word (Some I_FenceI) (hart_tlb h) ic) /\
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) txns ram ram /\
  exists trace,
    sail_run effects (Sail.fetch tt) (sampled, mem) (ST.F_Base word) (sampled, mem) trace.
Proof.
  intros board cfg pc high word tlb ic1 ic txns mem effects Hsize Hrel Hprofile
    Hbare Halign Hrange Hpmp Hlegal Htable Hhtif Hdecode.
  pose proof (scalar_fencei_raw_low_bits word Hdecode) as Hword.
  destruct (scalar_sail_board_bare_fetch32 ram_size hid h sampled rom ram
    Hsize Hrel Hprofile Hbare Halign Hword Hrange Hpmp Hlegal Htable Hhtif)
    as (Hsource & Hbus & trace & Hfetch).
  change (decode32 (ram_word32 ram (hart_pc h)) = Some I_FenceI) in Hdecode.
  rewrite Hdecode in Hsource.
  split; [exact Hsource |].
  split; [exact Hbus |].
  exists trace. exact Hfetch.
Qed.
