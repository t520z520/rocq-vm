(** * Replay the nonstandard aligned first CLINT store fragment from its walk *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan ClockBridge PCBridge MemComposition
  ScalarAccessPaging ScalarAccessVirtualWrite ScalarPagingProfilePreservation SatpModePreservation ScalarAccessExecuteStore ScalarAccessTrapHandler ScalarAccessOrdinaryTrapHandler
  ScalarAccessDirectTranslationCache ScalarAccessSourceTranslation Sv39EquivWalkBody Sv39EquivWalkRun
  ScalarAccessBoardTranslationProfile ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardRamRoute ScalarAccessBoardExactPmaClintNarrowWindowSource
  BoardMmioTrace ScalarAccessFaultAddress ScalarAccessSourceGeometry ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaTranslatedMmioProjection FenceEquiv.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreRangeVirtual
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreRangeDeviceVirtual
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreRangeNonstandard
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreRangeNonstandardPhysical.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_first_store_range_nonstandard_from_walk
    va pa w len rest (source : word64) h pre tlb' walk sys :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let first := Z.of_nat len in
  let context := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  0 < first < width_bytes_Z w ->
  @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
    ST.returnM (first, width_bytes_Z w - first) ->
  scalar_virtual_ranges true va w = (va, len) :: rest ->
  scalar_clint_window pa first ->
  scalar_aligned_odd_range pa len = true ->
  is_aligned va w = false ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  R_hart h pre ->
  R_scalar_direct_translation_cache tlb pre ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 pre ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) pre = Z_to_bv 64 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists translated ttrans trace,
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans = walk /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r pre) /\
    R_hart (set_tlb h tlb') translated /\
    R_scalar_direct_translation_cache tlb' translated /\
    sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
      (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w source)
      walk (StoreFault ExcStoreAccessFault va [] tlb') /\
    bus_txns_step bus walk sys sys /\
    board_mmio_trace board walk = [] /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w) (scalar_store_payload w source)
        (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, context, sail_pc translated)))
      (translated, mem) trace.
Proof.
  intros cs priv tlb eff mem ai first context Hlen Hsplit
    Hplan Hrange Hnative Hva Hactive Htranslation Hram Hsingle Hhart Hcache Hpaging
    Hsatp Hcontrols Hid Hlegal.
  destruct Hcontrols as [Hpma Hhtif Hukte Hsse Hpbmt].
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by (split; [reflexivity | apply Z.le_refl]).
  pose proof (scalar_paging_registers_from_hart h pre eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h pre (sys_rom sys)
    (sys_ram sys) AccStore va walk pa tlb' Hhart Hcache Hprofile Sv39PermStore
    (fun _ => Hukte) Hsse Hpbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va pre (sys_ram sys)
      (scalar_exact_board_pte_pma_regions 0x80000000 0 pre Hsize Hpma)
      (R_hart_pmp _ _ Hhart) Hlegal Hhtif)
    Htranslation Hram)
    as (translated & ttrans & Htranslate & Hptw & Htranslated & Hdata_cache & Hframe).
  assert (Htranslated_id : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0).
  { rewrite Hframe by discriminate. exact Hid. }
  assert (Htranslated_pma : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Hframe by discriminate. exact Hpma. }
  destruct (sail_scalar_is_vmem_active_board board mem cs eff pre Hprofile) as (tpage & Hpage).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff translated
    (scalar_paging_registers_from_hart (set_tlb h tlb') translated eff Htranslated Hpaging Hsatp))
    as (tpost & Hpost).
  rewrite Hactive in Hpage, Hpost.
  pose proof (scalar_exact_board_data_walk_routes cs priv tlb tlb' va pa AccStore
    walk sys Hsingle Htranslation Hram) as Hwalk.
  pose proof (scalar_exact_board_translated_data_mmio_suffix cs priv tlb tlb' va pa AccStore
    walk [] (sys_ram sys) Htranslation Hram) as Hproject.
  rewrite app_nil_r in Hproject.
  assert (Hlen_bound : (1 <= len <= 8)%nat).
  { unfold first, width_bytes_Z in Hlen. clear - Hlen.
    destruct w; cbv [width_bytes] in Hlen; lia. }
  destruct (scalar_exact_board_clint_translated_first_store_range_nonstandard
    va pa w len rest source cs priv tlb tlb' walk sys sys
    Hva Hactive Hplan Htranslation Hwalk (proj1 Hlen_bound) Hrange Hnative) as (Hsource & Hroute).
  assert (Hgva : Sail.access_is_gva ai = false).
  { unfold ai, Sail.access_is_gva. destruct eff; reflexivity. }
  assert (Htarget : scalar_fault_address va pa pa = va).
  { unfold scalar_fault_address. now rewrite Z.sub_diag, bv_add_Z_0. }
  set (fragment := scalar_virtual_store_piece (width_bytes_Z w) (scalar_store_payload w source) 0 first).
  assert (Hrun : exists trace,
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w) (scalar_store_payload w source)
        (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, context, sail_pc translated)))
      (translated, mem) trace).
  { destruct (scalar_exact_board_clint_first_range_nonstandard_physical_store_fault
      pa len fragment cs eff sys translated Hlen_bound Hrange Hnative
      Htranslated_pma (R_hart_pmp _ _ Htranslated) Hlegal Htranslated_id)
      as [(tea & Hea) | (tea & twrite & Hea & Hwrite)].
    - pose proof (sail_vmem_write_addr_two_fragments_low_announce_fault board va pa pa w first source ai
        pre translated mem mem tpage ttrans tea tpost Hgva Hlen Hsplit Hpage Htranslate Hea Hpost) as Hfault.
      cbv beta iota zeta in Hfault. rewrite Htarget in Hfault. exact Hfault.
    - assert (Hvalue : exists trace, sail_run handle
        (Sail.mem_write_value (ST.Physaddr pa) first fragment
          (ST.AccessInfo_eff_privilege ai) (ST.Store ST.Data) ST.PBMT_PMA false false false)
        (translated, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt))
        (translated, mem) trace).
      { unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
        exists (twrite ++ []). eapply sail_run_bind; [exact Hwrite|constructor]. }
      destruct Hvalue as (tvalue & Hvalue).
      pose proof (sail_vmem_write_addr_two_fragments_low_value_fault board va pa pa w first source ai
        pre translated mem mem tpage ttrans tea tvalue tpost Hgva Hlen Hsplit Hpage Htranslate Hea Hvalue Hpost)
        as Hfault.
      cbv beta iota zeta in Hfault. rewrite Htarget in Hfault. exact Hfault. }
  destruct Hrun as (trace & Hrun).
  exists translated, ttrans, trace.
  exact (conj Hptw (conj Hframe (conj Htranslated (conj Hdata_cache
    (conj Htranslate (conj Hsource (conj Hroute (conj Hproject Hrun)))))))).
Qed.
