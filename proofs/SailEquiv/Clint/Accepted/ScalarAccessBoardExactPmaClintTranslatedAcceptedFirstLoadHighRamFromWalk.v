(** * A CLINT low word and RAM high word from two actual source walks *)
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
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadFromWalk
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighSuccessFromRange
  ScalarAccessBoardExactPmaClintTranslatedHighRamLoadFragment
  ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessReadRam
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessSourceBoardMacro BoardMmioTrace.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_clint_translated_first_load_ram_high_from_walks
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
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) ->
  scalar_uniform_width pa_low 4%nat = W4 ->
  scalar_clint_window pa_low 4 ->
  ~ scalar_clint_native_register_rejected pa_low W4 ->
  pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true ->
  translate_addr_direct cfg cs tlb_mid priv AccLoad fault_va walk_high (TransOk pa_high tlb') ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_high 4 pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high 4 = true ->
  scalar_source_single_hart sys ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low ram ram ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high ram ram ->
  bus_txns_step bus walk_low sys sys ->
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
  exists mid high ttrans_low ttrans_high trace reads_high (payload_low : mword 32),
    let vlow := bv_zero_extend 64 payload_low in
    let payload_high := scalar_ram_read_payload ram pa_high 4 in
    let data_trace := walk_low ++ (BusLoad pa_low W4 RData, BusOk vlow) ::
      walk_high ++ reads_high in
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
      (LoadOk (word_to_le_bytes W4 vlow ++ mem_read_bytes ram pa_high 4) tlb') /\
    bus_txns_step bus data_trace sys sys /\
    board_mmio_trace board data_trace = [(BusLoad pa_low W4 RData, BusOk vlow)] /\
    R_hart (set_tlb h tlb') high /\
    R_scalar_direct_translation_cache tlb' high /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r high = ST.register_lookup r s).
Proof.
  intros cs priv tlb eff rom ram mem ai bus fault_va
    Hmis Hactive Hplan Hsrc_low Hwidth_low Hwindow_low Haccept Hallow_low
    Hsrc_high Hallow_high Hrange_high Hsingle Hram_low Hram_high Hroute_low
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
  assert (Hregions_high : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) high =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Hframe by discriminate. exact Hregions. }
  assert (Hhtif_high : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) high = None).
  { rewrite Hframe by discriminate. exact Hhtif. }
  destruct (scalar_exact_board_translated_high_ram_load_fragment cs priv tlb_mid tlb'
    mid high sys fault_va pa_high ai walk_high ttrans_high eq_refl Hsrc_high Htranslate_high
    Hregions_high Hhtif_high (R_hart_pmp _ _ Hhigh) Hlegal Hallow_high Hrange_high Hsingle Hram_high)
    as (reads_high & thigh & Hsource_high & Hroute_high & Hproject_high & Hhigh_run).
  assert (Hsecond : second = (fault_va, 4%nat)).
  { unfold fault_va. destruct (scalar_paged_w8_first_four_split va second Hplan) as [_ ->].
    reflexivity. }
  assert (Hsource_second : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb_mid
    [second] (walk_high ++ reads_high) (LoadOk (mem_read_bytes ram pa_high 4) tlb')).
  { exact (eq_ind_r (fun range => scalar_read_ranges translate_addr_direct cfg cs priv [] tlb_mid
      [range] (walk_high ++ reads_high) (LoadOk (mem_read_bytes ram pa_high 4) tlb'))
      Hsource_high Hsecond). }
  pose proof (scalar_exact_board_ram_high_word_payload_bytes ram pa_high) as Hbytes.
  rewrite <- Hbytes in Hsource_second.
  assert (Horiginal_sys : scalar_source_board_ram sys ram = sys).
  { unfold ram. destruct sys. reflexivity. }
  change (bus_txns_step bus (walk_high ++ reads_high) sys
    (scalar_source_board_ram sys ram)) in Hroute_high.
  rewrite Horiginal_sys in Hroute_high.
  destruct (scalar_exact_board_clint_translated_accepted_first_load_high_success_from_range
    va pa_low pa_high second cs priv tlb tlb_mid tlb' walk_low walk_high reads_high sys sys sys
    s mid high ai payload (scalar_ram_read_payload ram pa_high 4) tpage
    (ttrans_low ++ (tread_low ++ [])) thigh
    Hmis Hactive Hplan Hsrc_low Hroute_low Hwidth_low Hwindow_low Haccept Hallow_low
    Hsource_second Hroute_high Hresponse Hpage Hlow Hhigh_run)
    as (trace & Hvirtual & Hsource & Hroute).
  set (low := (BusLoad pa_low W4 RData, BusOk (bv_zero_extend 64 payload))).
  change (load_scalar_using translate_addr_direct cfg cs priv [] tlb va W8
    (walk_low ++ low :: walk_high ++ reads_high)
    (LoadOk (word_to_le_bytes W4 (bv_zero_extend 64 payload) ++
      word_to_le_bytes W4 (bv_zero_extend 64 (scalar_ram_read_payload ram pa_high 4))) tlb'))
    in Hsource.
  rewrite Hbytes in Hsource.
  assert (Hmmio : board_mmio_trace board (walk_low ++ low :: walk_high ++ reads_high) = [low]).
  { replace (low :: walk_high ++ reads_high) with ([low] ++ (walk_high ++ reads_high)) by reflexivity.
    transitivity (board_mmio_trace board ([low] ++ (walk_high ++ reads_high))).
    - exact (scalar_exact_board_translated_data_mmio_suffix cs priv tlb tlb_mid va pa_low
        AccLoad walk_low ([low] ++ (walk_high ++ reads_high)) ram Hsrc_low Hram_low).
    - transitivity (board_mmio_trace board [low] ++ board_mmio_trace board (walk_high ++ reads_high)).
      + exact (board_mmio_trace_app board [low] (walk_high ++ reads_high)).
      + change (board_mmio_trace board (walk_high ++ reads_high) = []) in Hproject_high.
        rewrite Hproject_high, app_nil_r.
        exact (scalar_exact_board_clint_singleton_load_projection pa_low W4
          (BusOk (bv_zero_extend 64 payload)) Hwindow_low). }
  exists mid, high, ttrans_low, ttrans_high, trace, reads_high, payload.
  exact (conj Htranslate_low (conj Htranslate_high
    (conj Htrace_low (conj Htrace_high (conj Hvirtual (conj Hsource
      (conj Hroute (conj Hmmio (conj Hhigh (conj Hcache_high Hframe)))))))))).
Qed.
