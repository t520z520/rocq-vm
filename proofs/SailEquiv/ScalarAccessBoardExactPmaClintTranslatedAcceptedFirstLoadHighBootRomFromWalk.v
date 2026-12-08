(** * A split load with an accepted CLINT word followed by the boot ROM page word *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv FenceEquiv Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessSourceTranslation ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedNativeLoadFragment ClintEquiv_Profile MemComposition ScalarAccessVirtualRead
  ScalarAccessTrapHandler ClockBridge PCBridge
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstWord
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadFromWalk
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighSuccess
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondWord.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslatedBootRomLoadSource
  ScalarAccessBoardExactPmaTranslatedBootRomLoadPhysical ScalarAccessBoardExactPmaTranslatedWordPairLoad
  ScalarAccessReadRam ScalarAccessBoardExactPmaClintTranslatedHighRamLoadFragment
  ScalarAccessBoardExactPmaClintTranslatedWordLoadSuccessSource
  ScalarAccessBoardExactPmaTranslatedMmioProjection BoardMmioTrace.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_clint_translated_first_load_high_boot_rom_success_from_walks
    h sys s va pa_low second walk_low walk_high tlb_mid tlb' :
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
  let pa_high := scalar_boot_rom_load_pa in
  let allowed_high := pmp_check (csr_pmp cs) eff pa_high W4 AccLoad in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) ->
  scalar_uniform_width pa_low 4%nat = W4 ->
  scalar_clint_window pa_low 4 ->
  ~ scalar_clint_native_register_rejected pa_low W4 ->
  pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true ->
  translate_addr_direct cfg cs tlb_mid priv AccLoad fault_va walk_high (TransOk pa_high tlb') ->
  allowed_high = true ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low ram ram ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high ram ram ->
  bus_txns_step bus walk_low sys sys ->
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
  exists mid high ttrans_low ttrans_high trace (payload_low : mword 32),
    let payload_high := scalar_ram_read_payload rom pa_high 4 in
    let vlow := bv_zero_extend 64 payload_low in
    let data_trace := walk_low ++ (BusLoad pa_low W4 RData, BusOk vlow) ::
      walk_high ++ [scalar_boot_rom_load_txn sys] in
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
      (LoadOk (word_to_le_bytes W4 vlow ++ scalar_boot_rom_load_bytes sys) tlb') /\
    bus_txns_step bus data_trace sys sys /\
    board_mmio_trace board data_trace =
      [(BusLoad pa_low W4 RData, BusOk vlow)] /\
    R_hart (set_tlb h tlb') high /\
    R_scalar_direct_translation_cache tlb' high /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r high = ST.register_lookup r s).
Proof.
  intros cs priv tlb eff rom ram mem ai bus fault_va pa_high allowed_high
    Hmis Hactive Hplan Hsrc_low Hwidth_low Hwindow_low Haccept Hallow_low
    Hsrc_high Hallow_high Hram_low Hram_high Hroute_low Hroute_high
    Hhart Hcache Hpaging Hsatp Hhartid Hclint Hregions Hhtif Huser Hsse Hpbmt Hlegal.
  destruct (scalar_clint_translated_accepted_first_word cfg cs priv AccLoad tlb va W8 4%nat
    second walk_low pa_low tlb_mid Hplan Hsrc_low Hwidth_low Hwindow_low Haccept)
    as (_ & _ & Haddress_low).
  assert (Hrem_low : Z.rem (bv_unsigned pa_low) 4 = 0) by (rewrite Haddress_low; reflexivity).
  destruct (scalar_exact_board_clint_accepted_first_word_from_walk h sys s va pa_low walk_low tlb_mid
    Hwindow_low Hrem_low Haccept Hallow_low Hsrc_low Hram_low Hhart Hcache Hpaging Hsatp
    Hhartid Hclint Hregions Hhtif Huser Hsse Hpbmt Hlegal)
    as (mid & ttrans_low & tread_low & payload & Htranslate_low & Htrace_low & Hlow & Hresponse &
      Hmid & Hcache_mid & Hframe_mid).
  set (h_mid := set_tlb h tlb_mid).
  fold h_mid in Hmid.
  pose proof (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) as Hprofile.
  pose proof (scalar_paging_registers_from_hart h_mid mid eff Hmid Hpaging Hsatp) as Hprofile_mid.
  assert (Hregions_mid : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) mid =
    scalar_exact_board_pma_regions 0x80000000).
  { now rewrite Hframe_mid by discriminate. }
  assert (Hhtif_mid : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) mid = None).
  { now rewrite Hframe_mid by discriminate. }
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by (split; [reflexivity | apply Z.le_refl]).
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
  assert (Hhartid_high : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) high = Z_to_bv 64 0).
  { rewrite Hframe by discriminate. exact Hhartid. }
  assert (Hregions_high : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) high =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Hframe by discriminate. exact Hregions. }
  assert (Hhtif_high : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) high = None).
  { rewrite Hframe by discriminate. exact Hhtif. }
  set (payload_high := scalar_ram_read_payload rom pa_high 4).
  destruct (scalar_exact_board_boot_rom_load_physical cs eff sys high Hhartid_high
    Hregions_high Hhtif_high (R_hart_pmp _ _ Hhigh) Hlegal Hallow_high) as [tread_high Hread_high].
  change (sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
    (ST.Physaddr pa_high) 4 false false false)
    (high, mem) (Values.Ok payload_high) (high, mem) tread_high) in Hread_high.
  assert (Hhigh_run : sail_run handle
    (Sail.translate_and_read_value (ST.Virtaddr fault_va) 4 (ST.Load ST.Data) ai false false false)
    (mid, mem) (Values.Ok (ST.Physaddr pa_high, payload_high)) (high, mem)
    (ttrans_high ++ (tread_high ++ []))).
  { unfold Sail.translate_and_read_value.
    eapply sail_run_bind with (tr1 := ttrans_high) (tr2 := tread_high ++ []); [exact Htranslate_high|].
    cbn beta iota zeta.
    eapply sail_run_bind with (tr1 := tread_high) (tr2 := []); [exact Hread_high|constructor]. }
  destruct (scalar_clint_translated_word_load_success va pa_low cs priv tlb tlb_mid walk_low
    sys sys Hsrc_low Hwindow_low Hwidth_low Haccept Hallow_low Hroute_low)
    as (v & Hresponse_low & Hsource_low & Hbus_low).
  change (sail_clint_transaction 0x02000000 0xC0000 (BusLoad pa_low W4 RData)
    (sys_clint sys) = (BusOk v, sys_clint sys)) in Hresponse_low.
  rewrite Hresponse in Hresponse_low. injection Hresponse_low as Hvalue. subst v.
  destruct (scalar_exact_board_translated_boot_rom_load_source fault_va cs priv tlb_mid tlb'
    walk_high sys sys Hsrc_high Hallow_high Hroute_high) as (Hsource_high & Hbus_high & Hproject_high).
  assert (Hsecond : second = (fault_va, 4%nat)).
  { unfold fault_va. destruct (scalar_paged_w8_first_four_split va second Hplan) as [_ ->].
    reflexivity. }
  pose proof (scalar_exact_board_ram_high_word_payload_bytes rom pa_high) as Hbytes.
  change (word_to_le_bytes W4 (bv_zero_extend 64 payload_high) = scalar_boot_rom_load_bytes sys) in Hbytes.
  change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb_mid [(fault_va, 4%nat)]
    (walk_high ++ [scalar_boot_rom_load_txn sys]) (LoadOk (scalar_boot_rom_load_bytes sys) tlb')) in Hsource_high.
  rewrite <- Hbytes in Hsource_high.
  assert (Hsource_second : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb_mid
    [second] (walk_high ++ [scalar_boot_rom_load_txn sys])
    (LoadOk (word_to_le_bytes W4 (bv_zero_extend 64 payload_high)) tlb')).
  { exact (eq_ind_r (fun range => scalar_read_ranges translate_addr_direct cfg cs priv [] tlb_mid
      [range] (walk_high ++ [scalar_boot_rom_load_txn sys])
      (LoadOk (word_to_le_bytes W4 (bv_zero_extend 64 payload_high)) tlb')) Hsource_high Hsecond). }
  destruct (scalar_exact_board_translated_word_pair_load va pa_low pa_high second cs priv tlb tlb_mid tlb'
    (walk_low ++ [(BusLoad pa_low W4 RData, BusOk (bv_zero_extend 64 payload))])
    (walk_high ++ [scalar_boot_rom_load_txn sys])
    sys sys sys s mid high ai payload payload_high tpage
    (ttrans_low ++ (tread_low ++ [])) (ttrans_high ++ (tread_high ++ []))
    Hmis Hactive Hplan Hsource_low Hsource_second Hbus_low Hbus_high Hpage Hlow Hhigh_run)
    as (trace & Hvirtual & Hsource & Hroute).
  set (low_txn := (BusLoad pa_low W4 RData, BusOk (bv_zero_extend 64 payload))).
  assert (Hprojection : board_mmio_trace board
    ((walk_low ++ [low_txn]) ++ (walk_high ++ [scalar_boot_rom_load_txn sys])) =
      [low_txn]).
  { rewrite (board_mmio_trace_app board (walk_low ++ [low_txn]) (walk_high ++ [scalar_boot_rom_load_txn sys])).
    assert (Hlow_projection : board_mmio_trace board (walk_low ++ [low_txn]) = [low_txn]).
    { transitivity (board_mmio_trace board [low_txn]).
      - exact (scalar_exact_board_translated_data_mmio_suffix cs priv tlb tlb_mid va pa_low
          AccLoad walk_low [low_txn] ram Hsrc_low Hram_low).
      - exact (scalar_exact_board_clint_singleton_load_projection pa_low W4
          (BusOk (bv_zero_extend 64 payload)) Hwindow_low). }
    assert (Hhigh_projection : board_mmio_trace board (walk_high ++ [scalar_boot_rom_load_txn sys]) = []).
    { transitivity (board_mmio_trace board [scalar_boot_rom_load_txn sys]).
      - exact (scalar_exact_board_translated_data_mmio_suffix cs priv tlb_mid tlb' fault_va pa_high
          AccLoad walk_high [scalar_boot_rom_load_txn sys] ram Hsrc_high Hram_high).
      - exact Hproject_high. }
    now rewrite Hlow_projection, Hhigh_projection, app_nil_r. }
  change (load_scalar_using translate_addr_direct cfg cs priv [] tlb va W8
    ((walk_low ++ [low_txn]) ++ (walk_high ++ [scalar_boot_rom_load_txn sys]))
    (LoadOk (word_to_le_bytes W4 (bv_zero_extend 64 payload) ++
      word_to_le_bytes W4 (bv_zero_extend 64 payload_high)) tlb')) in Hsource.
  rewrite Hbytes in Hsource.
  rewrite <- app_assoc in Hsource, Hroute, Hprojection.
  exists mid, high, ttrans_low, ttrans_high, trace, payload.
  exact (conj Htranslate_low (conj Htranslate_high
    (conj Htrace_low (conj Htrace_high (conj Hvirtual (conj Hsource
      (conj Hroute (conj Hprojection (conj Hhigh (conj Hcache_high Hframe)))))))))).
Qed.
