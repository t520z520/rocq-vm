(** * Classify generated and source singleton paged W8 CLINT split stores *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan ClockBridge PCBridge MemComposition
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation ScalarAccessExecuteStore ScalarAccessTrapHandler ScalarAccessOrdinaryTrapHandler
  ScalarAccessDirectTranslationCache ScalarAccessSourceTranslation Sv39EquivWalkBody Sv39EquivWalkRun
  ScalarAccessBoardTranslationProfile ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardRamRoute ScalarAccessBoardExactPmaClintNarrowWindowSource
  BoardMmioTrace ScalarAccessFaultAddress ScalarAccessSourceGeometry ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaTranslatedMmioProjection.

From RocqVMProofs.SailEquiv Require Import FenceEquiv
  ScalarAccessBoardClintHartFrame ScalarAccessBoardCachePostlude
  ScalarAccessBoardExactPmaClintW8PlusFourLoadSource ScalarAccessBoardExactPmaClintW8PlusFourStoreSource
  ScalarAccessBoardExactPmaClintTranslatedW8SplitStoreDeviceBridge
  ClintEquiv_Profile ClintEquiv_TimerW4Store SailIrqUpdate
  ScalarAccessBoardExactPmaClintTranslatedW8SplitStoreTimerFromWalk
  ScalarAccessBoardExactPmaClintTranslatedW8SplitStorePmpBridge
  ScalarAccessBoardExactPmaClintTranslatedMisalignedStore
  ScalarAccessBoardExactPmaClintW8WordSplitRoute ScalarAccessBoardExactPmaClintSplitWindowSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_w8_split_store_classified_from_walk
    va pa (source : word64) h pre tlb' walk sys :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  scalar_clint_window pa 8 ->
  scalar_uniform_width pa 8%nat = W4 ->
  is_aligned pa W8 = false ->
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 8%nat)] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  R_hart h pre ->
  R_clint_hart_zero (sys_clint sys) pre ->
  R_scalar_direct_translation_cache tlb pre ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 pre ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) pre = Z_to_bv 64 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists translated written sys' ttrans trace fault suffix,
    scalar_clint_translated_misaligned_store_suffix pa source sys suffix sys' /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans = walk /\
    sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
      (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans /\
    (forall q, q <> sail_tlb_reg -> ST.register_lookup q translated = ST.register_lookup q pre) /\
    R_hart (set_tlb h tlb') written /\
    R_scalar_direct_translation_cache tlb' written /\
    R_clint_hart_zero (sys_clint sys') written /\
    (forall q, q <> r_mtime -> q <> r_mtimecmp ->
      ST.register_lookup q written = ST.register_lookup q translated) /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 (word_to_le_bytes W8 source)
      (walk ++ suffix) (StoreFault ExcStoreAccessFault fault [] tlb') /\
    bus_txns_step bus (walk ++ suffix) sys sys' /\
    board_mmio_trace board (walk ++ suffix) = board_mmio_trace board suffix /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) 8 (scalar_store_payload W8 source)
        (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg written,
        scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault, sail_pc written)))
      (written, mem) trace.
Proof.
  intros cs priv tlb eff mem ai Hrange Hwidth Hpa Hva Hactive Hplan Htranslation Hram
    Hsingle Hhart Hclint Hcache Hpaging Hsatp Hcontrols Hid Hlegal.
  pose proof (scalar_exact_board_translated_data_mmio_suffix cs priv tlb tlb' va pa AccStore
    walk) as Hprojection.
  assert (Hnon_timer :
    ((pmp_check (csr_pmp cs) eff pa W4 AccStore = false \/
       pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore = false) \/
      (pmp_check (csr_pmp cs) eff pa W4 AccStore = true /\
       pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore = true /\
       ScalarAccessBoardExactPmaClintW8FirstWordFaultSource.scalar_clint_w8_first_word_fault pa)) \/
    (exists timer, pa = scalar_clint_w8_plus_four_load_addr (Some timer) /\
      pmp_check (csr_pmp cs) eff pa W4 AccStore = true /\
      pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore = true)).
  { destruct (pmp_check (csr_pmp cs) eff pa W4 AccStore) eqn:Hfirst;
      [|now left; left; left].
    destruct (pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore) eqn:Hsecond;
      [|now left; left; right].
    destruct (scalar_clint_w8_word_split_route pa Hrange Hwidth)
      as (_ & [(timer & -> & _) | (Hreject & _)]).
    - right. exists timer. now repeat split.
    - left. right. exact (conj eq_refl (conj eq_refl Hreject)). }
  destruct Hnon_timer as [Hbranch | (timer & -> & Hfirst & Hsecond)].
  2: { destruct (scalar_exact_board_clint_translated_w8_split_store_timer_value_fault_from_walk
      timer va source h pre tlb' walk sys Hva Hactive Hplan Htranslation Hram Hsingle
      Hfirst Hsecond Hhart Hclint Hcache Hpaging Hsatp Hcontrols Hid Hlegal)
      as (translated & written & ttrans & trace & Hptw & Htranslate & Htranslate_frame & Hrelated & Hcache'
        & Hclint' & Hframe & Hsource & Hbus & Hwalk & Hrun).
    exists translated, written, (scalar_clint_w8_plus_four_store_sys (Some timer) sys source),
      ttrans, trace,
      (scalar_fault_address va (scalar_clint_w8_plus_four_load_addr (Some timer))
        (scalar_clint_w8_plus_four_fault_addr (Some timer))),
      (scalar_clint_w8_plus_four_store_txns (Some timer) source).
    split; [now apply ScalarClintTranslatedMisalignedStoreTimerPrefix|].
    refine (conj Hptw (conj Htranslate (conj Htranslate_frame (conj Hrelated (conj Hcache' (conj Hclint'
      (conj Hframe (conj Hsource (conj Hbus (conj _ Hrun)))))))))).
    now apply Hprojection with (ram := sys_ram sys). }
  destruct Hcontrols as [Hpma Hhtif Hukte Hsse Hpbmt].
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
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
  assert (Htranslated_clint : R_clint_hart_zero (sys_clint sys) translated).
  { destruct Hclint. constructor; rewrite Hframe by discriminate; assumption. }
  destruct (sail_scalar_is_vmem_active_board board mem cs eff pre Hprofile) as (tpage & Hpage).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff translated
    (scalar_paging_registers_from_hart (set_tlb h tlb') translated eff Htranslated Hpaging Hsatp))
    as (tpost & Hpost).
  rewrite Hactive in Hpage, Hpost.
  pose proof (scalar_exact_board_data_walk_routes cs priv tlb tlb' va pa AccStore
    walk sys Hsingle Htranslation Hram) as Hwalk.
  assert (Hresult : exists trace fault suffix,
    scalar_clint_translated_misaligned_store_suffix pa source sys suffix sys /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 (word_to_le_bytes W8 source)
      (walk ++ suffix) (StoreFault ExcStoreAccessFault fault [] tlb') /\
    bus_txns_step bus (walk ++ suffix) sys sys /\
    sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) 8 (scalar_store_payload W8 source)
      (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated,
        scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault, sail_pc translated)))
      (translated, mem) trace).
  { destruct Hbranch as [Hdeny | (Hfirst & Hsecond & Hreject)].
    - destruct (scalar_exact_board_clint_translated_w8_split_store_pmp_fault_pair
        va pa source cs priv tlb tlb' walk sys sys pre translated tpage ttrans tpost
        Hrange Hwidth Hpa Hva Hactive Hplan Htranslation Hwalk Hdeny Htranslated_id
        Htranslated_pma (R_hart_pmp _ _ Htranslated) Hlegal Hpage Htranslate Hpost)
        as (trace & Hsource & Hbus & Hrun).
      exists trace, (scalar_fault_address va pa
        (if pmp_check (csr_pmp cs) eff pa W4 AccStore then bv_add_Z pa 4 else pa)), [].
      split; [constructor|]. now rewrite app_nil_r.
    - destruct (scalar_exact_board_clint_translated_w8_split_store_first_device_fault_pair
        va pa source cs priv tlb tlb' walk sys sys pre translated tpage ttrans tpost
        Hreject Hva Hactive Hplan Htranslation Hwalk Hfirst Hsecond Htranslated_id
        Htranslated_pma (R_hart_pmp _ _ Htranslated) Hlegal Hpage Htranslate Hpost)
        as (trace & Hsource & Hbus & Hrun).
      exists trace, va, [scalar_clint_window_store_fault_txn pa W4 source].
      split; [constructor|exact (conj Hsource (conj Hbus Hrun))].
      change (scalar_clint_window pa 4).
      unfold scalar_clint_window in Hrange |- *. lia. }
  destruct Hresult as (trace & fault & suffix & Hsuffix & Hsource & Hbus & Hrun).
  exists translated, translated, sys, ttrans, trace, fault, suffix.
  refine (conj Hsuffix (conj Hptw (conj Htranslate (conj Hframe (conj Htranslated (conj Hdata_cache
    (conj Htranslated_clint (conj _ (conj Hsource (conj Hbus (conj _ Hrun))))))))))).
  - reflexivity.
  - now apply Hprojection with (ram := sys_ram sys).
Qed.
