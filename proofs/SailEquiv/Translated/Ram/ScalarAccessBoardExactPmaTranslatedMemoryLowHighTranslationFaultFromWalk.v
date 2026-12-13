(** * A translated RAM or boot ROM range followed by a high translation fault *)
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
  ScalarAccessSourceTranslation ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessVirtualRead ScalarAccessTrapHandler ClockBridge PCBridge RamChunks
  ScalarAccessBoardExactPmaTranslatedRangePairLoadHighAccessFault
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessSourceTranslationFault ScalarAccessBoardSourceTranslationFault
  ScalarAccessBoardExactPmaClintTranslatedSplitLoadProjection.


Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Local Lemma sail_translate_and_read_fault_only va width ai mid mem ctx ttranslate :
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg mid, ctx, sail_pc mid) in
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data)
    (ST.AccessInfo_eff_privilege ai))
    (mid, mem) (Values.Err (ctx, tt)) (mid, mem) ttranslate ->
  exists trace,
    sail_run handle
      (Sail.translate_and_read_value (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (mid, mem) (Values.Err outcome) (mid, mem) trace.
Proof.
  intros outcome Htranslate.
  assert (Htrap : exists trace,
    sail_run handle (Sail.trap ctx) (mid, mem) outcome (mid, mem) trace).
  { unfold Sail.trap, outcome, sail_priv_reg, sail_pc.
    eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Htrap as [ttrap Htrap].
  exists (ttranslate ++ ttrap).
  unfold Sail.translate_and_read_value.
  eapply sail_run_bind; [exact Htranslate|].
  cbn beta iota zeta. rewrite <- (app_nil_r ttrap).
  eapply sail_run_bind with (tr1 := ttrap) (tr2 := []); [exact Htrap|constructor].
Qed.

Theorem scalar_exact_board_translated_memory_low_high_translation_fault_from_walks
    from_rom h sys s va pa_low w len second walk_low walk_high tlb_mid exc :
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
  let fault_va := fst second in
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) ->
  scalar_exact_board_memory_read_range from_rom cs eff pa_low len ->
  scalar_source_single_hart sys ->
  translate_addr_direct cfg cs tlb_mid priv AccLoad fault_va walk_high (TransFault exc) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low ram ram ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high ram ram ->
  bus_txns_step bus walk_low sys sys ->
  bus_txns_step bus walk_high sys sys ->
  R_hart h s ->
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
  exists mid ttrans_low ttrans_high trace reads_low ctx fault,
    let data_trace := (walk_low ++ reads_low) ++ walk_high in
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
      (s, mem) (Values.Ok (ST.Physaddr pa_low, ST.PBMT_PMA, tt)) (mid, mem) ttrans_low /\
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr fault_va) (ST.Load ST.Data) (pmp_sail_priv eff))
      (mid, mem) (Values.Err (ctx, tt)) (mid, mem) ttrans_high /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans_low = walk_low /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans_high = walk_high /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
      (s, mem)
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg mid, ctx, sail_pc mid)))
      (mid, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w data_trace
      (LoadFault exc fault_va tlb_mid) /\
    bus_txns_step bus data_trace sys sys /\
    board_mmio_trace board data_trace = [] /\
    R_hart (set_tlb h tlb_mid) mid /\
    R_scalar_direct_translation_cache tlb_mid mid /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r mid = ST.register_lookup r s) /\
    Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap ctx) =
      Z_to_bv 6 (exception_code exc) /\
    ST.ExceptionContext_excinfo ctx = fault_va /\
    ST.ExceptionContext_excinfo_is_gva ctx = false /\
    Sv39EquivWalkBody.sv39_walk_exception AccLoad fault = exc /\
    (exists exception, ctx = Sail.make_exception_context exception fault_va false None).
Proof.
  intros cs priv tlb eff rom ram image mem ai bus fault_va
    Hmis Hactive Hplan Hsrc_low Hallow_low Hsingle
    Hsrc_high Hram_low Hram_high Hroute_walk_low Hroute_high
    Hhart Hcache Hpaging Hsatp Hregions Hhtif Huser Hsse Hpbmt Hlegal.
  destruct (scalar_exact_board_translated_read_range_sizes va w len second Hplan)
    as [Hlen_low _].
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
  pose proof (scalar_exact_board_pte_denials_paired 0x80000000 0 cs fault_va mid ram
    (scalar_exact_board_pte_pma_regions 0x80000000 0 mid Hsize Hregions_mid)
    (R_hart_pmp _ _ Hmid) Hlegal) as Hdenials_high.
  pose proof (scalar_sail_board_fault_translation_trace_success 0x80000000 0 cs tlb_mid
    priv AccLoad fault_va walk_high exc ram Hsize Hsrc_high Hram_high) as Hsuccess_high.
  destruct (scalar_source_direct_translation_fault_runs_sail board cfg h_mid mid rom ram AccLoad
    fault_va walk_high exc Hmid Hcache_mid Hprofile_mid Sv39PermLoad
    Huser_mid Hsse_mid Hpbmt_mid Hreads_high Hdenials_high Hsrc_high Hsuccess_high Hram_high)
    as (ttrans_high & ctx & fault & Htranslate_high & Htrace_high & Hcause & Haddr & Hgva & Hfault & Hctx).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hprofile) as (tpage & Hpage).
  rewrite Hactive in Hpage.
  destruct (scalar_exact_board_translated_memory_read_range from_rom cs priv tlb tlb_mid
    s mid sys va pa_low len ai walk_low ttrans_low Hlen_low eq_refl Hsrc_low Htranslate_low
    Hregions_mid Hhtif_mid (R_hart_pmp _ _ Hmid) Hlegal Hallow_low Hsingle Hram_low Hroute_walk_low)
    as (reads_low & tread_low & Hsource_low & Hroute_low & Hprojection_low & Hlow_run).
  assert (Hsource_second : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb_mid
    [second] walk_high (LoadFault exc fault_va tlb_mid)).
  { assert (Hsecond : second = (fault_va, snd second)) by (destruct second; reflexivity).
    refine (eq_ind_r (fun range => scalar_read_ranges translate_addr_direct cfg cs priv [] tlb_mid
      [range] walk_high (LoadFault exc fault_va tlb_mid)) _ Hsecond).
    constructor. exact Hsrc_high. }
  destruct (sail_translate_and_read_fault_only fault_va (Z.of_nat (snd second)) ai
    mid mem ctx ttrans_high Htranslate_high) as [thigh Hhigh_run].
  destruct (scalar_exact_board_translated_range_pair_load_high_fault
    va pa_low w len second cs priv tlb tlb_mid tlb_mid (walk_low ++ reads_low) walk_high exc fault_va ctx
    sys sys sys s mid mid ai (mem_read_bytes image pa_low len)
    (scalar_ram_read_payload image pa_low len) tpage tread_low thigh
    Hmis Hactive Hplan Hsource_low Hsource_second Hroute_low Hroute_high Hpage Hlow_run Hhigh_run)
    as (trace & Hvirtual & Hsource & Hroute).
  change (board_mmio_trace board (walk_low ++ reads_low) = []) in Hprojection_low.
  assert (Hprojection : board_mmio_trace board ((walk_low ++ reads_low) ++ walk_high) = []).
  { rewrite (board_mmio_trace_app board (walk_low ++ reads_low) walk_high), Hprojection_low.
    exact (scalar_exact_board_failed_load_walk_projects_no_mmio cs priv tlb_mid
      fault_va walk_high exc ram Hsrc_high Hram_high). }
  exists mid, ttrans_low, ttrans_high, trace, reads_low, ctx, fault.
  exact (conj Htranslate_low (conj Htranslate_high (conj Htrace_low (conj Htrace_high
    (conj Hvirtual (conj Hsource (conj Hroute (conj Hprojection (conj Hmid (conj Hcache_mid
      (conj Hframe_mid (conj Hcause (conj Haddr (conj Hgva (conj Hfault Hctx))))))))))))))).
Qed.
