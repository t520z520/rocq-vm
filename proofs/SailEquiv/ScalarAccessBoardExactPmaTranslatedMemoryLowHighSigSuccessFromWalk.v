(** * A translated RAM or boot ROM read followed by a successful SIG version read *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  BoardMmioTrace ScalarAccessSourceBoardMacro ScalarAccessReadRam
  ScalarAccessBoardExactPmaTranslatedMmioProjection
  SailBridge SailRun PmpEquiv FenceEquiv SailPhysicalBus SailScalarPhysicalBus HartStateEquiv
  Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaTwoSuccessfulWalks
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessVirtualRead ScalarAccessTrapHandler ClockBridge PCBridge RamChunks
  ScalarAccessBoardExactPmaTranslatedWordPairLoad
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadPhysical
  ScalarAccessBoardExactPmaClintTranslatedHighRamLoadFragment
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_translated_memory_low_high_sig_success_from_walks
    from_rom h sys s va pa_low second walk_low walk_high tlb_mid tlb' :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let bus := bus_route_step board (MasterHart 0) in
  let high_va := fst second in
  let pa_high := scalar_sig_version_load_pa in
  let image := scalar_exact_board_read_image from_rom sys in
  let payload_low := scalar_ram_read_payload image pa_low 4 in
  let payload_high := Z_to_bv 32 0x10001 in
  let bytes_low := mem_read_bytes image pa_low 4 in
  let bytes_high := word_to_le_bytes W4 scalar_sig_version_load_value in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) ->
  scalar_exact_board_memory_read_range from_rom cs eff pa_low 4 ->
  translate_addr_direct cfg cs tlb_mid priv AccLoad high_va walk_high (TransOk pa_high tlb') ->
  pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true ->
  scalar_source_single_hart sys ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low ram ram ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high ram ram ->
  bus_txns_step bus walk_low sys sys ->
  bus_txns_step bus walk_high sys sys ->
  R_hart h s ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_scalar_direct_translation_cache tlb s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  (pmp_sail_priv eff = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 1 0) ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists mid high ttrans_low ttrans_high trace reads_low,
    let data_trace := (walk_low ++ reads_low) ++ (walk_high ++ [scalar_sig_version_load_txn]) in
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
      (s, mem) (Values.Ok (ST.Physaddr pa_low, ST.PBMT_PMA, tt)) (mid, mem) ttrans_low /\
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr high_va) (ST.Load ST.Data) (pmp_sail_priv eff))
      (mid, mem) (Values.Ok (ST.Physaddr pa_high, ST.PBMT_PMA, tt)) (high, mem) ttrans_high /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans_low = walk_low /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans_high = walk_high /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) 8 (ST.Load ST.Data) ai false false false)
      (s, mem)
      (Values.Ok (scalar_read_join_fragments 8 4 payload_low payload_high))
      (high, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 data_trace
      (LoadOk (bytes_low ++ bytes_high) tlb') /\
    bus_txns_step bus data_trace sys sys /\
    board_mmio_trace board data_trace = [scalar_sig_version_load_txn] /\
    R_hart (set_tlb h tlb') high /\
    R_scalar_direct_translation_cache tlb' high /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r high = ST.register_lookup r s).
Proof.
  intros cs priv tlb eff rom ram mem ai bus high_va pa_high image payload_low payload_high bytes_low bytes_high
    Hmis Hactive Hplan Hsrc_low Hallow_low
    Hsrc_high Hallow_high Hsingle Hram_low Hram_high Hroute_walk_low Hroute_walk_high
    Hhart Hhartid Hcache Hpaging Hsatp Hregions Hhtif Huser Hsse Hpbmt Hlegal.
  pose proof (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (scalar_exact_board_two_successful_walks h s rom ram ram AccLoad
    va high_va pa_low pa_high walk_low walk_high tlb_mid tlb' Sv39PermLoad
    Hsrc_low Hsrc_high Hram_low Hram_high Hhart Hcache Hpaging Hsatp
    Hregions Hhtif Huser Hsse Hpbmt Hlegal) as
    (mid & high & ttrans_low & ttrans_high & Htranslate_low & Htranslate_high &
      Htrace_low & Htrace_high & Hmid & Hhigh & Hcache_mid & Hcache_high & Hframe_mid & Hframe).
  assert (Hregions_mid : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) mid =
    scalar_exact_board_pma_regions 0x80000000).
  { now rewrite Hframe_mid by discriminate. }
  assert (Hhtif_mid : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) mid = None).
  { now rewrite Hframe_mid by discriminate. }
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hprofile) as (tpage & Hpage).
  rewrite Hactive in Hpage.
  assert (Hregions_high : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) high =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Hframe by discriminate. exact Hregions. }
  assert (Hhartid_high : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) high = Z_to_bv 64 0).
  { now rewrite Hframe by discriminate. }
  destruct (scalar_exact_board_translated_memory_read_range from_rom cs priv tlb tlb_mid
    s mid sys va pa_low 4 ai walk_low ttrans_low ltac:(clear; lia)
    eq_refl Hsrc_low Htranslate_low Hregions_mid Hhtif_mid (R_hart_pmp _ _ Hmid)
    Hlegal Hallow_low Hsingle Hram_low Hroute_walk_low)
    as (reads_low & tread_low & Hsource_low & Hroute_low & Hprojection_low & Hlow_run).
  destruct (scalar_exact_board_sig_version_load_physical cs eff sys high Hhartid_high
    Hregions_high (R_hart_pmp _ _ Hhigh) Hlegal Hallow_high) as [tread_high Hread_high].
  change (sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
    (ST.Physaddr pa_high) 4 false false false)
    (high, mem) (Values.Ok payload_high) (high, mem) tread_high) in Hread_high.
  assert (Hhigh_run : sail_run handle
    (Sail.translate_and_read_value (ST.Virtaddr high_va) 4 (ST.Load ST.Data) ai false false false)
    (mid, mem) (Values.Ok (ST.Physaddr pa_high, payload_high)) (high, mem)
    (ttrans_high ++ (tread_high ++ []))).
  { unfold Sail.translate_and_read_value.
    eapply sail_run_bind with (tr1 := ttrans_high) (tr2 := tread_high ++ []); [exact Htranslate_high|].
    cbn beta iota zeta.
    eapply sail_run_bind with (tr1 := tread_high) (tr2 := []); [exact Hread_high|constructor]. }
  destruct (scalar_exact_board_translated_sig_version_load_source high_va cs priv tlb_mid tlb'
    walk_high sys sys Hsrc_high Hallow_high Hroute_walk_high)
    as (Hsource_high & Hroute_high & Hprojection_high).
  assert (Hsecond : second = (high_va, 4%nat)).
  { unfold high_va. destruct (scalar_paged_w8_first_four_split va second Hplan) as [_ ->].
    reflexivity. }
  assert (Hsource_second : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb_mid
    [second] (walk_high ++ [scalar_sig_version_load_txn])
    (LoadOk (word_to_le_bytes W4 (bv_zero_extend 64 payload_high)) tlb')).
  { exact (eq_ind_r (fun range => scalar_read_ranges translate_addr_direct cfg cs priv [] tlb_mid
      [range] (walk_high ++ [scalar_sig_version_load_txn])
      (LoadOk (word_to_le_bytes W4 (bv_zero_extend 64 payload_high)) tlb')) Hsource_high Hsecond). }
  pose proof (scalar_exact_board_ram_high_word_payload_bytes image pa_low) as Hbytes.
  change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, 4%nat)]
    (walk_low ++ reads_low) (LoadOk bytes_low tlb_mid)) in Hsource_low.
  change (word_to_le_bytes W4 (bv_zero_extend 64 payload_low) = bytes_low) in Hbytes.
  rewrite <- Hbytes in Hsource_low.
  destruct (scalar_exact_board_translated_word_pair_load va pa_low pa_high second cs priv tlb tlb_mid tlb'
    (walk_low ++ reads_low) (walk_high ++ [scalar_sig_version_load_txn]) sys sys sys s mid high ai
    payload_low payload_high tpage tread_low (ttrans_high ++ (tread_high ++ []))
    Hmis Hactive Hplan Hsource_low Hsource_second Hroute_low Hroute_high Hpage Hlow_run Hhigh_run)
    as (trace & Hvirtual & Hsource & Hroute).
  change (load_scalar_using translate_addr_direct cfg cs priv [] tlb va W8
    ((walk_low ++ reads_low) ++ (walk_high ++ [scalar_sig_version_load_txn]))
    (LoadOk (word_to_le_bytes W4 (bv_zero_extend 64 payload_low) ++ bytes_high) tlb')) in Hsource.
  rewrite Hbytes in Hsource.
  change (board_mmio_trace board (walk_low ++ reads_low) = []) in Hprojection_low.
  assert (Hprojection : board_mmio_trace board
      ((walk_low ++ reads_low) ++ (walk_high ++ [scalar_sig_version_load_txn])) =
      [scalar_sig_version_load_txn]).
  { rewrite (board_mmio_trace_app board (walk_low ++ reads_low) (walk_high ++ [scalar_sig_version_load_txn])),
      Hprojection_low.
    transitivity (board_mmio_trace board [scalar_sig_version_load_txn]).
    - exact (scalar_exact_board_translated_data_mmio_suffix cs priv tlb_mid tlb'
        high_va pa_high AccLoad walk_high [scalar_sig_version_load_txn] ram Hsrc_high Hram_high).
    - exact Hprojection_high. }
  exists mid, high, ttrans_low, ttrans_high, trace, reads_low.
  exact (conj Htranslate_low (conj Htranslate_high
    (conj Htrace_low (conj Htrace_high (conj Hvirtual (conj Hsource
      (conj Hroute (conj Hprojection (conj Hhigh (conj Hcache_high Hframe)))))))))).
Qed.
