(** * Actual translated lower-SIG-edge store fault after page-table reads *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ClockBridge PCBridge HartStateEquiv PmpEquiv Sv39EquivPmpScan Sv39EquivWalkRun Sv39EquivWalkBody
  ScalarPagingProfilePreservation SatpModePreservation FenceEquiv
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessDirectTranslationCache ScalarAccessPaging ScalarAccessGeometry
  ScalarAccessSourceTranslation ScalarAccessSourceGeometry ScalarAccessSourceRamTrace
  ScalarAccessSourceBoardMacro ScalarAccessOrdinaryTrapHandler BoardMmioTrace
  ScalarAccessBoardExactPmaTranslatedSigLowerEdgeStoreGeometry
  ScalarAccessBoardExactPmaStoreFragmentDenial.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_sig_lower_edge_store_pma_fault_from_walk
    h sys s va pa w walk tlb' (data : mword (8 * width_bytes_Z w)) :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  bv_unsigned pa < 0x0C000000 < bv_unsigned pa + width_bytes_Z w ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  bus_txns_step bus walk sys sys ->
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
  exists translated ttrans trace,
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
      (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans = walk /\
    sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w) data
      (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated,
        scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va, sail_pc translated)))
      (translated, mem) trace /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w
      (bv_to_little_endian (width_bytes_Z w) 8 (bv_unsigned data)) walk
      (StoreFault ExcStoreAccessFault va [] tlb') /\
    bus_txns_step bus walk sys sys /\
    Forall scalar_ram_load_store_success walk /\
    board_mmio_trace board walk = [] /\
    R_hart (set_tlb h tlb') translated /\
    R_scalar_direct_translation_cache tlb' translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r s).
Proof.
  intros cs priv tlb eff rom ram mem ai Hedge Hactive Hsource
    Hram Hroute Hhart Hcache Hpaging Hsatp Hregions Hhtif Huser Hsse Hpbmt Hlegal.
  destruct (scalar_translated_sig_lower_edge_store_geometry cs priv tlb va walk pa tlb' w
    Hsource Hedge) as (Hmisalign & len & second & Hplan & Hpma).
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by (split; [lia | lia]).
  pose proof (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h s rom ram
    AccStore va walk pa tlb' Hhart Hcache
    Hprofile Sv39PermStore
    Huser Hsse Hpbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va s ram
      (scalar_exact_board_pte_pma_regions 0x80000000 0 s Hsize Hregions)
      (R_hart_pmp _ _ Hhart) Hlegal Hhtif)
    Hsource Hram)
    as (translated & ttrans & Htranslate & Hptw & Htranslated & Hdata_cache & Hframe).
  assert (Htranslated_pma : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Hframe by discriminate. exact Hregions. }
  pose proof (scalar_paging_registers_from_hart (set_tlb h tlb') translated eff
    Htranslated Hpaging Hsatp) as Hprofile_translated.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hprofile) as (tpaging & Hpaging_run).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff translated Hprofile_translated)
    as (tfaultpage & Hfaultpage).
  assert (Hwidth : 1 <= width_bytes_Z w <= 8) by (destruct w; cbv [width_bytes_Z width_bytes]; lia).
  assert (Hroom : 0 < 4096 - bv_unsigned va mod 4096 < width_bytes_Z w).
  { pose proof (scalar_direct_translation_page_offset cfg cs priv AccStore tlb va walk pa tlb'
      Hsource) as Hoff. change (bv_unsigned pa mod 4096 = bv_unsigned va mod 4096) in Hoff.
    assert (Hmod : bv_unsigned pa mod 4096 = bv_unsigned pa - 0x0BFFF000).
    { replace (bv_unsigned pa) with ((bv_unsigned pa - 0x0BFFF000) + 0xBFFF * 4096)
        at 1 by lia. rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
    rewrite <- Hoff, Hmod. lia. }
  set (first := 4096 - bv_unsigned va mod 4096).
  assert (Hsplit : @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
      ST.returnM (first, width_bytes_Z w - first)).
  { pose proof (sail_scalar_page_split va (width_bytes_Z w) Hwidth) as Hsplit.
    unfold scalar_first_page_bytes in Hsplit. fold first in Hsplit.
    rewrite Z.min_r in Hsplit by lia. exact Hsplit. }
  destruct (sail_scalar_virtual_ranges_agree va true w) as (f & remainder & Hcomputed & Hshape).
  rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
  assert (Hsecond : (0 <? width_bytes_Z w - first) = true) by (apply Z.ltb_lt; lia).
  rewrite Hsecond in Hshape. cbn [andb] in Hshape.
  assert (Hlen : len = Z.to_nat first) by congruence.
  assert (Hfirst : Z.of_nat len = first).
  { rewrite Hlen. rewrite Z2Nat.id; lia. }
  assert (Hdeny : pma_check_range cfg pa first AccStore false false = None).
  { rewrite <- Hfirst. exact Hpma. }
  destruct (scalar_exact_board_misaligned_store_initial_pma_denied
    0x80000000 cs priv tlb tlb' s translated rom ram va pa w first ai data walk
    tpaging ttrans tfaultpage Hsize Hmisalign
    (or_introl (conj Hactive (conj Hroom Hsplit))) Htranslated_pma eq_refl
    (ltac:(unfold ai, Sail.access_is_gva; destruct eff; reflexivity))
    (R_hart_pmp _ _ Htranslated) Hlegal Hdeny Hsource Hram Hpaging_run Htranslate Hfaultpage)
    as (trace & Hstore & Hstorebus & Hsafe & Hactual).
  assert (Hrequests : scalar_ram_macro_requests board walk).
  { eapply scalar_successful_ram_transactions_routable; [exact Hsafe | exact Hram]. }
  assert (Hrange : Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) walk).
  { eapply Forall_impl; [|exact Hrequests]. intros t Hreq. exact (proj1 Hreq). }
  pose proof (sail_board_ram_traffic_projects_empty 0x80000000 walk Hrange) as Hmmio.
  change (board_mmio_trace board walk = []) in Hmmio.
  exists translated, ttrans, trace.
  exact (conj Htranslate (conj Hptw (conj Hactual (conj Hstore
    (conj Hroute (conj Hsafe (conj Hmmio (conj Htranslated (conj Hdata_cache Hframe))))))))).
Qed.
