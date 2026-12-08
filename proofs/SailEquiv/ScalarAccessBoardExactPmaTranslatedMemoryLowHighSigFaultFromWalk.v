(** * A translated RAM or boot ROM range followed by a SIG version load rejected by the device or denied by PMP *)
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
  ScalarAccessBoardExactPmaTranslatedRangePairLoadHighAccessFault
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedHighSigLoadFaultVirtual
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadPmpFault
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_translated_memory_low_high_sig_fault_from_walks
    from_rom h sys s va pa_low w len second walk_low walk_high tlb_mid tlb' :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let image := scalar_exact_board_read_image from_rom sys in
  let mem := mkSailPhysicalMemory rom ram in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let bus := bus_route_step board (MasterHart 0) in
  let high_va := fst second in
  let pa_high := scalar_sig_version_load_pa in
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) ->
  scalar_exact_board_memory_read_range from_rom cs eff pa_low len ->
  scalar_source_single_hart sys ->
  translate_addr_direct cfg cs tlb_mid priv AccLoad high_va walk_high (TransOk pa_high tlb') ->
  (snd second = 4%nat -> pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = false) ->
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
  exists mid high ttrans_low ttrans_high trace reads_low (permitted : bool),
    let reads_high := if permitted then
      [(BusLoad pa_high (scalar_uniform_width pa_high (snd second)) RData, BusFault)] else [] in
    let data_trace := (walk_low ++ reads_low) ++ (walk_high ++ reads_high) in
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
      (s, mem) (Values.Ok (ST.Physaddr pa_low, ST.PBMT_PMA, tt)) (mid, mem) ttrans_low /\
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr high_va) (ST.Load ST.Data) (pmp_sail_priv eff))
      (mid, mem) (Values.Ok (ST.Physaddr pa_high, ST.PBMT_PMA, tt)) (high, mem) ttrans_high /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans_low = walk_low /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans_high = walk_high /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
      (s, mem)
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg high,
        scalar_fault_context true false high_va (Sail.zeros' 5), sail_pc high)))
      (high, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w data_trace
      (LoadFault ExcLoadAccessFault high_va tlb') /\
    bus_txns_step bus data_trace sys sys /\
    board_mmio_trace board data_trace = reads_high /\
    R_hart (set_tlb h tlb') high /\
    R_scalar_direct_translation_cache tlb' high /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r high = ST.register_lookup r s).
Proof.
  intros cs priv tlb eff rom ram image mem ai bus high_va pa_high
    Hmis Hactive Hplan Hsrc_low Hallow_low Hsingle
    Hsrc_high Hdeny_native Hram_low Hram_high Hroute_walk_low Hroute_walk_high
    Hhart Hhartid Hcache Hpaging Hsatp Hregions Hhtif Huser Hsse Hpbmt Hlegal.
  destruct (scalar_exact_board_translated_read_range_sizes va w len second Hplan)
    as [Hlen_low _].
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
  pose proof (scalar_paging_registers_from_hart (set_tlb h tlb') high eff Hhigh Hpaging Hsatp)
    as Hprofile_high.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff high Hprofile_high)
    as (tfaultpage & Hfaultpage).
  rewrite Hactive in Hfaultpage.
  assert (Hgva : Sail.access_is_gva ai = false).
  { unfold ai, Sail.access_is_gva. destruct eff; reflexivity. }
  assert (Hregions_high : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) high =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Hframe by discriminate. exact Hregions. }
  destruct (scalar_exact_board_translated_memory_read_range from_rom cs priv tlb tlb_mid
    s mid sys va pa_low len ai walk_low ttrans_low Hlen_low eq_refl Hsrc_low Htranslate_low
    Hregions_mid Hhtif_mid (R_hart_pmp _ _ Hmid) Hlegal Hallow_low Hsingle Hram_low Hroute_walk_low)
    as (reads_low & tread_low & Hsource_low & Hroute_low & Hprojection_low & Hlow_run).
  assert (Hhartid_high : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) high = Z_to_bv 64 0).
  { now rewrite Hframe by discriminate. }
  assert (Hlen_short : (1 <= snd second <= 7)%nat).
  { destruct (scalar_paged_two_range_split va w len second Hplan) as (Hfirst & _ & Hsecond).
    rewrite Hsecond. cbn [snd]. unfold width_bytes_Z in Hfirst.
    clear - Hfirst. destruct w; cbn [width_bytes] in *; lia. }
  assert (Hfragment : exists (permitted : bool) thigh,
    let reads := if permitted then
      [(BusLoad pa_high (scalar_uniform_width pa_high (snd second)) RData, BusFault)] else [] in
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb_mid [(high_va, snd second)]
      (walk_high ++ reads) (LoadFault ExcLoadAccessFault high_va tlb') /\
    bus_txns_step bus (walk_high ++ reads) sys sys /\
    board_mmio_trace board (walk_high ++ reads) = reads /\
    sail_run handle
      (Sail.translate_and_read_value (ST.Virtaddr high_va) (Z.of_nat (snd second))
        (ST.Load ST.Data) ai false false false)
      (mid, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg high,
        scalar_fault_context true false high_va (Sail.zeros' 5), sail_pc high))) (high, mem) thigh).
  { destruct (Nat.eq_dec (snd second) 4) as [Hfour | Hnot].
    - destruct (scalar_exact_board_sig_version_load_fragment_pmp_fault cs priv tlb_mid tlb'
        mid high sys high_va ai walk_high ttrans_high tfaultpage
        (Hdeny_native Hfour) Hregions_high eq_refl Hgva (R_hart_pmp _ _ Hhigh) Hlegal
        Hsrc_high Hram_high Htranslate_high Hfaultpage)
        as (thigh & Hhigh_source & Hprojection_high & Hhigh_run).
      exists false, thigh. cbn beta iota zeta. rewrite app_nil_r, Hfour.
      exact (conj Hhigh_source (conj Hroute_walk_high (conj Hprojection_high Hhigh_run))).
    - destruct (scalar_exact_board_short_sig_load_fragment_fault cs priv tlb_mid tlb'
        mid high sys high_va (snd second) ai walk_high ttrans_high tfaultpage
        Hlen_short Hnot Hregions_high Hhartid_high eq_refl Hgva (R_hart_pmp _ _ Hhigh) Hlegal
        Hsrc_high Hram_high Hroute_walk_high Htranslate_high Hfaultpage) as
        (permitted & suffix & thigh & Hchecks & Hhigh_source & Hroute_high & Hprojection_high & Hhigh_run).
      exists permitted, thigh.
      exact (conj Hhigh_source (conj Hroute_high (conj Hprojection_high Hhigh_run))). }
  destruct Hfragment as
    (permitted & thigh & Hhigh_source & Hroute_high & Hprojection_high & Hhigh_run).
  set (reads_high := if permitted then
    [(BusLoad pa_high (scalar_uniform_width pa_high (snd second)) RData, BusFault)] else [])
    in Hhigh_source, Hroute_high, Hprojection_high.
  change (sail_run handle
    (Sail.translate_and_read_value (ST.Virtaddr high_va) (Z.of_nat (snd second)) (ST.Load ST.Data) ai false false false)
    (mid, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg high,
      scalar_fault_context true false high_va (Sail.zeros' 5), sail_pc high))) (high, mem) thigh)
    in Hhigh_run.
  assert (Hsecond : second = (high_va, snd second)) by (destruct second; reflexivity).
  assert (Hsource_second : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb_mid
    [second] (walk_high ++ reads_high) (LoadFault ExcLoadAccessFault high_va tlb')).
  { exact (eq_ind_r (fun range => scalar_read_ranges translate_addr_direct cfg cs priv [] tlb_mid
      [range] (walk_high ++ reads_high) (LoadFault ExcLoadAccessFault high_va tlb')) Hhigh_source Hsecond). }
  destruct (scalar_exact_board_translated_range_pair_load_high_access_fault
    va pa_low w len second cs priv tlb tlb_mid tlb' (walk_low ++ reads_low) (walk_high ++ reads_high) high_va
    sys sys sys s mid high ai (mem_read_bytes image pa_low len)
    (scalar_ram_read_payload image pa_low len) tpage tread_low thigh
    Hmis Hactive Hplan Hsource_low Hsource_second Hroute_low Hroute_high Hpage Hlow_run Hhigh_run)
    as (trace & Hvirtual & Hsource & Hroute).
  change (board_mmio_trace board (walk_low ++ reads_low) = []) in Hprojection_low.
  assert (Hprojection : board_mmio_trace board ((walk_low ++ reads_low) ++ (walk_high ++ reads_high)) = reads_high).
  { rewrite (board_mmio_trace_app board (walk_low ++ reads_low) (walk_high ++ reads_high)),
      Hprojection_low, Hprojection_high. reflexivity. }
  exists mid, high, ttrans_low, ttrans_high, trace, reads_low, permitted.
  exact (conj Htranslate_low (conj Htranslate_high
    (conj Htrace_low (conj Htrace_high (conj Hvirtual (conj Hsource
      (conj Hroute (conj Hprojection (conj Hhigh (conj Hcache_high Hframe)))))))))).
Qed.
