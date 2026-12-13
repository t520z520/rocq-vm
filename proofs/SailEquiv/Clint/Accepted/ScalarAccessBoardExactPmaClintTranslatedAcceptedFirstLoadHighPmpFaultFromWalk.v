(** * A CLINT low word followed by a PMP-denied word from two actual source walks *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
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
  ScalarAccessBoardExactPmaClintTranslatedNativeLoadFragment ClintEquiv_Profile
  ScalarAccessTrapHandler ClockBridge PCBridge
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstWord
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadFromWalk
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighAccessFault
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessBoardExactPmaTranslatedHighWordPmpFault
  ScalarAccessBoardExactPmaTranslatedMmioProjection BoardMmioTrace.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_clint_translated_first_load_high_pmp_fault_from_walks
    h sys s va pa_low pa_high second walk_low walk_high tlb_mid tlb' attrs :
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
  scalar_uniform_width pa_low 4%nat = W4 ->
  scalar_clint_window pa_low 4 ->
  ~ scalar_clint_native_register_rejected pa_low W4 ->
  pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true ->
  translate_addr_direct cfg cs tlb_mid priv AccLoad fault_va walk_high (TransOk pa_high tlb') ->
  pma_check_range cfg pa_high 4 AccLoad false false = Some attrs ->
  allowed_high = false ->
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
  exists mid high ttrans_low ttrans_high trace v,
    let data_trace := walk_low ++ (BusLoad pa_low W4 RData, BusOk v) :: walk_high in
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
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg high,
        scalar_fault_context true false fault_va (Sail.zeros' 5), sail_pc high)))
      (high, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 data_trace
      (LoadFault ExcLoadAccessFault fault_va tlb') /\
    bus_txns_step bus data_trace sys sys /\
    board_mmio_trace board data_trace = [(BusLoad pa_low W4 RData, BusOk v)] /\
    R_hart (set_tlb h tlb') high /\
    R_scalar_direct_translation_cache tlb' high /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r high = ST.register_lookup r s).
Proof.
  intros cs priv tlb eff rom ram mem ai bus fault_va allowed_high
    Hmis Hactive Hplan Hsrc_low Hwidth_low Hwindow_low Haccept Hallow_low
    Hsrc_high Hpma_high Hdeny_high Hram_low Hram_high Hroute_low Hroute_high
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
  pose proof (scalar_paging_registers_from_hart (set_tlb h tlb') high eff Hhigh Hpaging Hsatp)
    as Hprofile_high.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hprofile) as (tpage & Hpage).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff high Hprofile_high)
    as (tfaultpage & Hfaultpage).
  rewrite Hactive in Hpage, Hfaultpage.
  assert (Hframe : forall r, r <> sail_tlb_reg -> ST.register_lookup r high = ST.register_lookup r s).
  { intros r Hreg. now rewrite Hframe_high, Hframe_mid. }
  assert (Hgva : Sail.access_is_gva ai = false).
  { unfold ai, Sail.access_is_gva. destruct eff; reflexivity. }
  assert (Halign_high : is_aligned pa_high W4 = true).
  { pose proof (scalar_paged_second_range_page_aligned va W8 4%nat second Hplan) as Hoffset_va.
    pose proof (scalar_direct_translation_page_offset cfg cs priv AccLoad tlb_mid
      fault_va walk_high pa_high tlb' Hsrc_high) as Hoffset_pa.
    change (bv_unsigned fault_va mod 4096 = 0) in Hoffset_va.
    unfold is_aligned. apply bool_decide_true.
    change (bv_unsigned pa_high mod 4 = 0).
    rewrite (Znumtheory.Zmod_div_mod 4 4096)
      by (try lia; exists 1024; reflexivity).
    now rewrite Hoffset_pa, Hoffset_va. }
  assert (Hregions_high : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) high =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Hframe by discriminate. exact Hregions. }
  destruct (scalar_exact_board_translated_high_word_pmp_fault
    cs priv tlb_mid tlb' mid high sys fault_va pa_high ai walk_high ttrans_high tfaultpage attrs
    eq_refl Hgva Hsrc_high Htranslate_high Hfaultpage Hregions_high
    (R_hart_pmp _ _ Hhigh) Hlegal Halign_high Hdeny_high Hpma_high)
    as (thigh & Hhigh_source & Hhigh_run).
  assert (Hsecond : second = (fault_va, 4%nat)).
  { unfold fault_va. destruct (scalar_paged_w8_first_four_split va second Hplan) as [_ ->].
    reflexivity. }
  assert (Hsource_second : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb_mid
    [second] walk_high (LoadFault ExcLoadAccessFault fault_va tlb')).
  { exact (eq_ind_r (fun range => scalar_read_ranges translate_addr_direct cfg cs priv [] tlb_mid
      [range] walk_high (LoadFault ExcLoadAccessFault fault_va tlb')) Hhigh_source Hsecond). }
  destruct (scalar_exact_board_clint_translated_accepted_first_load_high_access_fault
    va pa_low second cs priv tlb tlb_mid tlb' walk_low walk_high fault_va sys sys sys
    s mid high ai payload tpage (ttrans_low ++ (tread_low ++ [])) thigh
    Hmis Hactive Hplan Hsrc_low Hroute_low Hwidth_low Hwindow_low Haccept Hallow_low
    Hsource_second Hroute_high Hresponse Hpage Hlow Hhigh_run)
    as (trace & Hvirtual & Hsource & Hroute).
  set (low := (BusLoad pa_low W4 RData, BusOk (bv_zero_extend 64 payload))).
  assert (Hmmio : board_mmio_trace board (walk_low ++ low :: walk_high) = [low]).
  { change (board_mmio_trace board (walk_low ++ ([low] ++ walk_high)) = [low]).
    transitivity (board_mmio_trace board ([low] ++ walk_high)).
    - exact (scalar_exact_board_translated_data_mmio_suffix cs priv tlb tlb_mid va pa_low
        AccLoad walk_low ([low] ++ walk_high) ram Hsrc_low Hram_low).
    - transitivity (board_mmio_trace board [low] ++ board_mmio_trace board walk_high).
      + exact (board_mmio_trace_app board [low] walk_high).
      + pose proof (scalar_exact_board_data_walk_projects_no_mmio cs priv tlb_mid tlb'
          fault_va pa_high AccLoad walk_high ram Hsrc_high Hram_high) as Hproject_high.
        change (board_mmio_trace board walk_high = []) in Hproject_high.
        rewrite Hproject_high, app_nil_r.
        exact (scalar_exact_board_clint_singleton_load_projection pa_low W4
          (BusOk (bv_zero_extend 64 payload)) Hwindow_low). }
  exists mid, high, ttrans_low, ttrans_high, trace, (bv_zero_extend 64 payload).
  exact (conj Htranslate_low (conj Htranslate_high
    (conj Htrace_low (conj Htrace_high (conj Hvirtual (conj Hsource
      (conj Hroute (conj Hmmio (conj Hhigh (conj Hcache_high Hframe)))))))))).
Qed.
