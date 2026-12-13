(** * A translated boot ROM low word and CLINT high word from actual source walks *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace ScalarAccessSourceBoardMacro
  ScalarAccessReadRam ScalarAccessBoardExactPmaClintTranslatedHighRamLoadFragment
  ScalarAccessBoardExactPmaTranslatedFirstWordGeometry
  ScalarAccessBoardExactPmaTranslatedBootRomEndLoadSource
  ScalarAccessBoardExactPmaTranslatedBootRomEndLoadPhysical
  ScalarAccessBoardExactPmaClintTranslatedWordLoadSuccessSource
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry
  ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessBoardExactPmaTranslatedWordPairLoad
  SailBridge SailRun PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv FenceEquiv Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessSourceTranslation ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedNativeLoadFragment ClintEquiv_Profile MemComposition ScalarAccessVirtualRead
  ScalarAccessTrapHandler ClockBridge PCBridge
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondWord.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_translated_rom_low_clint_high_load_from_walks
    h sys s va pa_low pa_high second walk_low walk_high tlb_mid tlb' :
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
  let fault_va := fst second in
  let allowed_high := pmp_check (csr_pmp cs) eff pa_high W4 AccLoad in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) ->
  pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true ->
  0x1000 <= bv_unsigned pa_low -> bv_unsigned pa_low + 4 <= 0x2000 ->
  scalar_source_single_hart sys ->
  translate_addr_direct cfg cs tlb_mid priv AccLoad fault_va walk_high (TransOk pa_high tlb') ->
  scalar_clint_window pa_high 4 ->
  ~ scalar_clint_native_register_rejected pa_high W4 ->
  allowed_high = true ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low ram ram ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high ram ram ->
  bus_txns_step bus walk_high sys sys ->
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero (sys_clint sys) s ->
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
  exists mid high ttrans_low ttrans_high trace (payload_high : mword 32),
    let payload_low := scalar_ram_read_payload rom pa_low 4 in
    let reads_low := [scalar_boot_rom_end_load_txn sys] in
    let vhigh := bv_zero_extend 64 payload_high in
    let data_trace := (walk_low ++ reads_low) ++
      (walk_high ++ [(BusLoad pa_high W4 RData, BusOk vhigh)]) in
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
      (s, mem) (Values.Ok (ST.Physaddr pa_low, ST.PBMT_PMA, tt)) (mid, mem) ttrans_low /\
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr fault_va) (ST.Load ST.Data) (pmp_sail_priv eff))
      (mid, mem) (Values.Ok (ST.Physaddr pa_high, ST.PBMT_PMA, tt)) (high, mem) ttrans_high /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans_low = walk_low /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans_high = walk_high /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) 8 (ST.Load ST.Data) ai false false false)
      (s, mem)
      (Values.Ok (scalar_read_join_fragments 8 4 payload_low payload_high))
      (high, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 data_trace
      (LoadOk (mem_read_bytes rom pa_low 4 ++ word_to_le_bytes W4 vhigh) tlb') /\
    bus_txns_step bus data_trace sys sys /\
    board_mmio_trace board data_trace = [(BusLoad pa_high W4 RData, BusOk vhigh)] /\
    R_hart (set_tlb h tlb') high /\
    R_scalar_direct_translation_cache tlb' high /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r high = ST.register_lookup r s).
Proof.
  intros cs priv tlb eff rom ram mem ai bus fault_va allowed_high
    Hmis Hactive Hplan Hsrc_low Hallow_low Hlo Hhi Hsingle
    Hsrc_high Hwindow_high Haccept_high Hallow_high Hram_low Hram_high Hroute_high
    Hhart Hcache Hpaging Hsatp Hhartid Hclint Hregions Hhtif Huser Hsse Hpbmt Hlegal.
  pose proof (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) as Hprofile.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000)
    by (split; [reflexivity | apply Z.le_refl]).
  pose proof (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va s ram
    (scalar_exact_board_pte_pma_regions 0x80000000 0 s Hsize Hregions)
    (R_hart_pmp _ _ Hhart) Hlegal Hhtif) as Hreads_low.
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h s rom ram AccLoad
    va walk_low pa_low tlb_mid Hhart Hcache Hprofile Sv39PermLoad
    Huser Hsse Hpbmt Hreads_low Hsrc_low Hram_low)
    as (mid & ttrans_low & Htranslate_low & Htrace_low & Hmid & Hcache_mid & Hframe_mid).
  set (h_mid := set_tlb h tlb_mid).
  fold h_mid in Hmid.
  pose proof (scalar_paging_registers_from_hart h_mid mid eff Hmid Hpaging Hsatp) as Hprofile_mid.
  assert (Hregions_mid : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) mid =
    scalar_exact_board_pma_regions 0x80000000).
  { now rewrite Hframe_mid by discriminate. }
  assert (Hhtif_mid : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) mid = None).
  { now rewrite Hframe_mid by discriminate. }
  assert (Huser_mid : pmp_sail_priv eff = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) mid) =
      MachineWord.N_to_word 1 0).
  { intro Hpriv. rewrite Hframe_mid by discriminate. exact (Huser Hpriv). }
  assert (Hsse_mid : Sail._get_MEnvcfg_SSE
    (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) mid) = MachineWord.N_to_word 1 0).
  { rewrite Hframe_mid by discriminate. exact Hsse. }
  assert (Hpbmt_mid : Sail._get_MEnvcfg_PBMTE
    (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) mid) = MachineWord.N_to_word 1 0).
  { rewrite Hframe_mid by discriminate. exact Hpbmt. }
  pose proof (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs fault_va mid ram
    (scalar_exact_board_pte_pma_regions 0x80000000 0 mid Hsize Hregions_mid)
    (R_hart_pmp _ _ Hmid) Hlegal Hhtif_mid) as Hreads_high.
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h_mid mid rom ram AccLoad
    fault_va walk_high pa_high tlb' Hmid Hcache_mid Hprofile_mid Sv39PermLoad
    Huser_mid Hsse_mid Hpbmt_mid Hreads_high Hsrc_high Hram_high)
    as (high & ttrans_high & Htranslate_high & Htrace_high & Hhigh & Hcache_high & Hframe_high).
  change (R_hart (set_tlb h tlb') high) in Hhigh.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hprofile) as (tpage & Hpage).
  rewrite Hactive in Hpage.
  assert (Hframe : forall r, r <> sail_tlb_reg -> ST.register_lookup r high = ST.register_lookup r s).
  { intros r Hreg. now rewrite Hframe_high, Hframe_mid. }
  assert (Hrem_high : Z.rem (bv_unsigned pa_high) 4 = 0).
  { destruct (scalar_clint_translated_accepted_second_word cfg cs tlb_mid priv AccLoad va 4%nat
      second walk_high pa_high tlb' Hplan Hsrc_high Hwindow_high Haccept_high)
      as [Haddress | Haddress]; rewrite Haddress; reflexivity. }
  assert (Hhartid_high : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) high = Z_to_bv 64 0).
  { rewrite Hframe by discriminate. exact Hhartid. }
  assert (Hregions_high : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) high =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Hframe by discriminate. exact Hregions. }
  assert (Hclint_high : R_clint_hart_zero (sys_clint sys) high).
  { destruct Hclint as [Hmsip Hmtime Hmtimecmp]. constructor; rewrite Hframe by discriminate; assumption. }
  destruct (scalar_exact_board_clint_translated_native_load_fragment
    fault_va pa_high W4 cs eff sys sys mid high ai ttrans_high
    Hwindow_high Hrem_high Haccept_high eq_refl Htranslate_high Hhartid_high Hclint_high
    Hregions_high (R_hart_pmp _ _ Hhigh) Hlegal Hallow_high)
    as (payload_high & tread_high & Hhigh_run & Hresponse_high).
  pose proof (scalar_exact_board_translated_first_word_rom_end cfg cs priv AccLoad tlb
    va W8 second walk_low pa_low tlb_mid Hplan Hsrc_low Hlo Hhi) as Hend.
  change (pa_low = scalar_boot_rom_end_load_pa) in Hend.
  subst pa_low.
  assert (Hhartid_mid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) mid = Z_to_bv 64 0).
  { rewrite Hframe_mid by discriminate. exact Hhartid. }
  destruct (scalar_exact_board_boot_rom_end_load_physical cs eff sys mid Hhartid_mid
    Hregions_mid Hhtif_mid (R_hart_pmp _ _ Hmid) Hlegal Hallow_low) as [tread_low Hread_low].
  set (payload_low := scalar_ram_read_payload rom scalar_boot_rom_end_load_pa 4).
  change (sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
    (ST.Physaddr scalar_boot_rom_end_load_pa) 4 false false false)
    (mid, mem) (Values.Ok payload_low) (mid, mem) tread_low) in Hread_low.
  assert (Hlow_run : sail_run handle
    (Sail.translate_and_read_value (ST.Virtaddr va) 4 (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Ok (ST.Physaddr scalar_boot_rom_end_load_pa, payload_low)) (mid, mem)
    (ttrans_low ++ (tread_low ++ []))).
  { unfold Sail.translate_and_read_value.
    eapply sail_run_bind with (tr1 := ttrans_low) (tr2 := tread_low ++ []); [exact Htranslate_low|].
    cbn beta iota zeta.
    eapply sail_run_bind with (tr1 := tread_low) (tr2 := []); [exact Hread_low|constructor]. }
  pose proof (scalar_exact_board_data_walk_routes cs priv tlb tlb_mid va scalar_boot_rom_end_load_pa
    AccLoad walk_low sys Hsingle Hsrc_low Hram_low) as Hroute_low_walk.
  destruct (scalar_exact_board_translated_boot_rom_end_load_source va cs priv tlb tlb_mid walk_low
    sys sys Hsrc_low Hallow_low Hroute_low_walk) as (Hsource_low & Hroute_low & Hproject_low).
  set (reads_low := [scalar_boot_rom_end_load_txn sys]).
  assert (Hprojection_low : board_mmio_trace board (walk_low ++ reads_low) = []).
  { transitivity (board_mmio_trace board reads_low).
    - exact (scalar_exact_board_translated_data_mmio_suffix cs priv tlb tlb_mid va
        scalar_boot_rom_end_load_pa AccLoad walk_low reads_low ram Hsrc_low Hram_low).
    - exact Hproject_low. }
  pose proof (scalar_paged_second_range_translated_word_width cfg cs tlb_mid priv va 4%nat
    second walk_high pa_high tlb' Hplan Hsrc_high) as Hwidth_high.
  destruct (scalar_clint_translated_word_load_success fault_va pa_high cs priv tlb_mid tlb'
    walk_high sys sys Hsrc_high Hwindow_high Hwidth_high Haccept_high Hallow_high Hroute_high)
    as (vhigh & Hresponse & Hsource_high & Hroute_high_word).
  change (sail_clint_transaction 0x02000000 0xC0000 (BusLoad pa_high W4 RData) (sys_clint sys) =
    (BusOk vhigh, sys_clint sys)) in Hresponse.
  rewrite Hresponse_high in Hresponse. injection Hresponse as Hvhigh. subst vhigh.
  assert (Hsecond : second = (fault_va, 4%nat)).
  { unfold fault_va. destruct (scalar_paged_w8_first_four_split va second Hplan) as [_ ->].
    reflexivity. }
  set (vhigh := bv_zero_extend 64 payload_high).
  set (high_txn := (BusLoad pa_high W4 RData, BusOk vhigh)).
  assert (Hsource_second : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb_mid
    [second] (walk_high ++ [high_txn]) (LoadOk (word_to_le_bytes W4 vhigh) tlb')).
  { exact (eq_ind_r (fun range => scalar_read_ranges translate_addr_direct cfg cs priv [] tlb_mid
      [range] (walk_high ++ [high_txn]) (LoadOk (word_to_le_bytes W4 vhigh) tlb'))
      Hsource_high Hsecond). }
  pose proof (scalar_exact_board_ram_high_word_payload_bytes rom scalar_boot_rom_end_load_pa) as Hbytes.
  change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, 4%nat)]
    (walk_low ++ reads_low) (LoadOk (mem_read_bytes rom scalar_boot_rom_end_load_pa 4) tlb_mid)) in Hsource_low.
  rewrite <- Hbytes in Hsource_low.
  destruct (scalar_exact_board_translated_word_pair_load va scalar_boot_rom_end_load_pa pa_high second cs priv tlb tlb_mid tlb'
    (walk_low ++ reads_low) (walk_high ++ [high_txn]) sys sys sys s mid high ai
    (scalar_ram_read_payload rom scalar_boot_rom_end_load_pa 4) payload_high tpage (ttrans_low ++ (tread_low ++ [])) (ttrans_high ++ (tread_high ++ []))
    Hmis Hactive Hplan Hsource_low Hsource_second Hroute_low Hroute_high_word Hpage Hlow_run Hhigh_run)
    as (trace & Hvirtual & Hsource & Hroute).
  change (load_scalar_using translate_addr_direct cfg cs priv [] tlb va W8
    ((walk_low ++ reads_low) ++ (walk_high ++ [high_txn]))
    (LoadOk (word_to_le_bytes W4 (bv_zero_extend 64 (scalar_ram_read_payload rom scalar_boot_rom_end_load_pa 4)) ++
      word_to_le_bytes W4 vhigh) tlb')) in Hsource.
  rewrite Hbytes in Hsource.
  assert (Hprojection : board_mmio_trace board ((walk_low ++ reads_low) ++ (walk_high ++ [high_txn])) =
    [high_txn]).
  { rewrite (board_mmio_trace_app board (walk_low ++ reads_low) (walk_high ++ [high_txn])), Hprojection_low.
    transitivity (board_mmio_trace board [high_txn]).
    - exact (scalar_exact_board_translated_data_mmio_suffix cs priv tlb_mid tlb' fault_va pa_high
        AccLoad walk_high [high_txn] ram Hsrc_high Hram_high).
    - exact (scalar_exact_board_clint_singleton_load_projection pa_high W4
        (BusOk vhigh) Hwindow_high). }
  exists mid, high, ttrans_low, ttrans_high, trace, payload_high.
  exact (conj Htranslate_low (conj Htranslate_high
    (conj Htrace_low (conj Htrace_high (conj Hvirtual (conj Hsource
      (conj Hroute (conj Hprojection (conj Hhigh (conj Hcache_high Hframe)))))))))).
Qed.
