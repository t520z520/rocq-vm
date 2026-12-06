(** * Paged base-word fetch realized directly from the source board translation *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus RamChunks BareFetch FenceEquiv
  ScalarAccessBoardTranslationProfile ScalarAccessSourceTranslation ScalarAccessBoardSourceWalk
  ScalarAccessBoardPagedFetch ScalarAccessDirectTranslationCache DirectTlbInvariant
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan Sv39EquivWalkBody.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_paged_fetch32_from_source ram_size hid h s rom ram pa tlb' walk :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  let word := ram_word32 ram pa in
  let hi := bv_add_Z pa 2 in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) pa (ram_half ram pa))
    hi (ram_half ram hi) in
  let txns := (walk ++ [ram_read_txn ram RFetch (pa, W2)]) ++ [ram_read_txn ram RFetch (hi, W2)] in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  translation_active cs priv = true ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  bv_extract 0 2 word = Z_to_bv 2 3 ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step base size) walk ram ram ->
  range_contains base size pa W4 = true ->
  pmp_check (csr_pmp cs) priv pa W4 AccFetch = true ->
  fetch_instr_direct cfg h txns (FetchOk 4 word (decode32 word) tlb' ic) /\
  bus_txns_step (ram_bus_step base size) txns ram ram /\
  exists fetched trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (s, mem) (ST.F_Base word) (fetched, mem) trace /\
    R_hart (set_tlb h tlb') fetched /\
    R_scalar_direct_translation_cache tlb' fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg pc cs priv base size mem word hi ic txns Hsize Hrel Hcache Hpaging Hsatp
    [Hpma Hhtif Hukte Hsse Hpbmt] Hlegal Hactive Halign Hword Hlow Hwalk Hrange Hpmp.
  destruct (scalar_source_direct_translation_runs_sail board cfg h s rom ram AccFetch
    pc walk pa tlb' Hrel Hcache (scalar_paging_registers_from_hart h s priv Hrel Hpaging Hsatp)
    Sv39PermFetch (fun _ => Hukte) Hsse Hpbmt
    (scalar_sail_board_ram_pte_reads_paired ram_size hid cs pc s ram Hsize
      (R_hart_pmp _ _ Hrel) Hlegal Hpma Hhtif) Hlow Hwalk)
    as (fetched & tr & Htranslate & Hhart & Hfetched_cache & Hframe).
  destruct (scalar_sail_board_paged_fetch32_from_low ram_size hid h s fetched rom ram pa tlb' walk tr
    Hrel Hsize Hframe Hpma Hactive Halign Hword (scalar_cache_unique _ _ Hcache) Hlow Hwalk
    Htranslate Hrange Hlegal Hpmp Hhtif) as (Hsource & Hbus & _ & trace & _ & Hfetch).
  split; [exact Hsource|]. split; [exact Hbus|]. exists fetched, trace. split; [exact Hfetch|].
  split; [exact Hhart|]. now split.
Qed.
