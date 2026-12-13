(** * Paged base fetch selected from the concrete board's direct cache *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv BareFetch
  RamChunks SailPhysicalBus SailScalarPhysicalBus FenceEquiv
  ScalarAccessPaging ScalarAccessBootPma ScalarAccessBoardPagedFetch
  ScalarAccessDirectTranslationCache ScalarAccessDirectTranslationSuccess
  Sv39EquivPmpScan Sv39EquivWalkRun Sv39EquivWalkBody.

Import ListNotations Sv39EquivWalkRun.
Open Scope Z_scope.

Theorem scalar_sail_board_paged_fetch32_from_direct_cache ram_size hid h s rom ram :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let asid := satp_asid (csr_satp cs) in
  let table := Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs)) in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  scalar_paging_registers cs priv s ->
  0 < ram_size <= 0x80000000 ->
  translation_active cs priv = true ->
  sv39_va_canonical pc = true ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  (pmp_sail_priv priv = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 1 0) ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  (forall e, tlb_direct_lookup tlb asid pc = Some e ->
    pte_check_perm cs priv AccFetch (tlb_pte e) = true) ->
  (tlb_direct_lookup tlb asid pc = None ->
    exists walk level pte, sv39_success_walk_reads cfg cs priv AccFetch base size pc s ram
      2 table walk level pte) ->
  (forall walk pa tlb', translate_addr_direct cfg cs tlb priv AccFetch pc walk (TransOk pa tlb') ->
    range_contains base size pa W4 = true /\
    pmp_check (csr_pmp cs) priv pa W4 AccFetch = true /\
    bv_extract 0 2 (ram_word32 ram pa) = Z_to_bv 2 3) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  exists pa tlb' icache txns s' tr,
    fetch_instr_direct cfg h txns
      (FetchOk 4 (ram_word32 ram pa) (decode32 (ram_word32 ram pa)) tlb' icache) /\
    bus_txns_step (ram_bus_step base size) txns ram ram /\
    sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Base (ram_word32 ram pa)) (s', mem) tr /\
    R_hart (set_tlb h tlb') s' /\
    R_scalar_direct_translation_cache tlb' s' /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r s' = ST.register_lookup r s).
Proof.
  intros board cfg pc cs priv tlb asid table base size mem handle
    Hrel Hcache Hpaging Hsize Hactive Hcanon Halign Huser Hsse Hpbmt Hhit Hmiss
    Hphysical Hlegal Htable Hhtif.
  destruct (scalar_direct_sv39_success_from_lookup_and_walk board cfg h s rom ram AccFetch pc
    Hrel Hcache Hpaging Hactive Hcanon Sv39PermFetch Huser Hsse Hpbmt Hhit Hmiss)
    as (pa & tlb' & walk & s' & t_low & Hlow & Hlow_run & Hwalk_trace & Hwalk &
      Hrelated & Hcache' & Hframe).
  destruct (Hphysical walk pa tlb' Hlow) as (Hrange & Hpmp & Hword).
  destruct (scalar_sail_board_paged_fetch32_from_low ram_size hid h s s' rom ram pa tlb' walk t_low
    Hrel Hsize Hframe Htable Hactive Halign Hword (scalar_cache_unique _ _ Hcache)
    Hlow Hwalk Hlow_run Hrange Hlegal Hpmp Hhtif)
    as (Hsource & Hbus & t_bytes & t_fetch & Hbytes & Hfetch).
  do 6 eexists. split; [exact Hsource|]. split; [exact Hbus|]. split; [exact Hfetch|].
  split; [exact Hrelated|]. split; assumption.
Qed.
