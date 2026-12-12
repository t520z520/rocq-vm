(** * Paged single-fragment W8 CLINT store faults *)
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

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStoreDeviceBridge
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStorePmpBridge
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStore
  ScalarAccessBoardExactPmaClintNarrowSplitStoreClassify
  ScalarAccessBoardExactPmaClintWindowWidthCases.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_misaligned_singleton_store_body
    va pa (source : word64) h tlb' walk sys :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  scalar_clint_window pa 8 ->
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 8%nat)] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists fault sys',
    sys' = BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint sys')
      (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys) /\
    (forall entry,
  R_hart h entry ->
  R_clint_hart_zero (sys_clint sys) entry ->
  R_scalar_direct_translation_cache tlb entry ->
  scalar_exact_board_sv39_controls 0x80000000 entry ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists written trace suffix,
    scalar_clint_translated_misaligned_store_suffix pa source sys suffix sys' /\
    R_hart (set_tlb h tlb') written /\
    R_scalar_direct_translation_cache tlb' written /\
    R_clint_hart_zero (sys_clint sys') written /\
    (forall q, q <> sail_tlb_reg -> q <> r_msip -> q <> r_mtimecmp -> q <> r_mtime ->
      ST.register_lookup q written = ST.register_lookup q entry) /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 (word_to_le_bytes W8 source)
      (walk ++ suffix) (StoreFault ExcStoreAccessFault fault [] tlb') /\
    bus_txns_step bus (walk ++ suffix) sys sys' /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) 8 (scalar_store_payload W8 source)
        (ST.Store ST.Data) ai false false false)
      (entry, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg written,
        scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault, sail_pc written)))
      (written, mem) trace).
Proof.
  intros cs priv tlb eff mem ai Hrange Hva Hactive Hplan Htranslation Hram
    Hsingle Hpaging Hsatp Hlegal.
  assert (Hpa : is_aligned pa W8 = false).
  { rewrite (scalar_exact_board_translated_store_alignment_eq cs priv tlb va walk pa tlb' W8 Htranslation).
    exact Hva. }
  assert (Hwalk_body : forall pre,
    R_hart h pre ->
    R_clint_hart_zero (sys_clint sys) pre ->
    R_scalar_direct_translation_cache tlb pre ->
    scalar_exact_board_sv39_controls 0x80000000 pre ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) pre = Z_to_bv 64 0 ->
    exists translated tpage ttrans tpost,
      R_hart (set_tlb h tlb') translated /\
      R_scalar_direct_translation_cache tlb' translated /\
      R_clint_hart_zero (sys_clint sys) translated /\
      (forall q, q <> sail_tlb_reg -> ST.register_lookup q translated = ST.register_lookup q pre) /\
      ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0 /\
      ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
        scalar_exact_board_pma_regions 0x80000000 /\
      sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
        (pre, mem) true (pre, mem) tpage /\
      sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
        (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans /\
      sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
        (translated, mem) true (translated, mem) tpost).
  { intros pre Hhart Hclint Hcache Hcontrols Hid.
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
    exists translated, tpage, ttrans, tpost.
    exact (conj Htranslated (conj Hdata_cache (conj Htranslated_clint
      (conj Hframe (conj Htranslated_id (conj Htranslated_pma (conj Hpage
        (conj Htranslate Hpost)))))))). }
  pose proof (scalar_exact_board_data_walk_routes cs priv tlb tlb' va pa AccStore
    walk sys Hsingle Htranslation Hram) as Hwalk.
  destruct (scalar_clint_window_misaligned_split_cases pa W8 Hrange Hpa)
    as [[chunk Hscope] | [_ [Hwindow Hwidth]]].
  2: {
    destruct (pmp_check (csr_pmp cs) eff pa W4 AccStore) eqn:Hfirst;
      [destruct (pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore) eqn:Hsecond|].
    - destruct (scalar_clint_w8_word_split_route pa Hwindow Hwidth)
        as (_ & [(timer & -> & _) | (Hreject & _)]).
      + exists (scalar_fault_address va (scalar_clint_w8_plus_four_load_addr (Some timer))
          (scalar_clint_w8_plus_four_fault_addr (Some timer))),
          (scalar_clint_w8_plus_four_store_sys (Some timer) sys source).
        split; [destruct timer; reflexivity|].
        intros pre Hhart Hclint Hcache Hcontrols Hid.
        destruct (scalar_exact_board_clint_translated_w8_split_store_timer_value_fault_from_walk
          timer va source h pre tlb' walk sys Hva Hactive Hplan Htranslation Hram Hsingle
          Hfirst Hsecond Hhart Hclint Hcache Hpaging Hsatp Hcontrols Hid Hlegal)
          as (translated & written & ttrans & trace & Hptw & Htranslate & Htranslate_frame &
              Hrelated & Hcache' & Hclint' & Hframe & Hsource & Hbus & _ & Hrun).
        exists written, trace, (scalar_clint_w8_plus_four_store_txns (Some timer) source).
        split; [now apply ScalarClintTranslatedMisalignedStoreTimerPrefix|].
        refine (conj Hrelated (conj Hcache' (conj Hclint' (conj _ (conj Hsource (conj Hbus Hrun)))))).
        intros q Hq _ Hcmp Htime. now rewrite Hframe, Htranslate_frame.
      + exists va, sys. split; [destruct sys; reflexivity|].
        intros pre Hhart Hclint Hcache Hcontrols Hid.
        destruct (Hwalk_body pre Hhart Hclint Hcache Hcontrols Hid)
          as (translated & tpage & ttrans & tpost & Htranslated & Hdata_cache & Htranslated_clint
            & Hframe & Htranslated_id & Htranslated_pma & Hpage & Htranslate & Hpost).
        destruct (scalar_exact_board_clint_translated_w8_split_store_first_device_fault_pair
          va pa source cs priv tlb tlb' walk sys sys pre translated tpage ttrans tpost
          Hreject Hva Hactive Hplan Htranslation Hwalk Hfirst Hsecond Htranslated_id
          Htranslated_pma (R_hart_pmp _ _ Htranslated) Hlegal Hpage Htranslate Hpost)
          as (trace & Hsource & Hbus & Hrun).
        exists translated, trace, [scalar_clint_window_store_fault_txn pa W4 source].
        split.
        * constructor. change (scalar_clint_window pa 4).
          unfold scalar_clint_window in Hrange |- *. lia.
        * refine (conj Htranslated (conj Hdata_cache (conj Htranslated_clint
                (conj _ (conj Hsource (conj Hbus Hrun)))))).
              intros q Hq _ _ _. exact (Hframe q Hq).
    - assert (Hdeny : pmp_check (csr_pmp cs) eff pa W4 AccStore = false \/
          pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore = false) by now right.
      exists (scalar_fault_address va pa
        (if pmp_check (csr_pmp cs) eff pa W4 AccStore then bv_add_Z pa 4 else pa)), sys.
      split; [destruct sys; reflexivity|].
      intros pre Hhart Hclint Hcache Hcontrols Hid.
      destruct (Hwalk_body pre Hhart Hclint Hcache Hcontrols Hid)
        as (translated & tpage & ttrans & tpost & Htranslated & Hdata_cache & Htranslated_clint
          & Hframe & Htranslated_id & Htranslated_pma & Hpage & Htranslate & Hpost).
      destruct (scalar_exact_board_clint_translated_w8_split_store_pmp_fault_pair
        va pa source cs priv tlb tlb' walk sys sys pre translated tpage ttrans tpost
        Hwindow Hwidth Hpa Hva Hactive Hplan Htranslation Hwalk Hdeny Htranslated_id
        Htranslated_pma (R_hart_pmp _ _ Htranslated) Hlegal Hpage Htranslate Hpost)
        as (trace & Hsource & Hbus & Hrun).
      exists translated, trace, []. split; [constructor|]. rewrite app_nil_r.
      refine (conj Htranslated (conj Hdata_cache (conj Htranslated_clint
              (conj _ (conj Hsource (conj Hbus Hrun)))))).
            intros q Hq _ _ _. exact (Hframe q Hq).
    - assert (Hdeny : pmp_check (csr_pmp cs) eff pa W4 AccStore = false \/
          pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore = false) by now left.
      exists (scalar_fault_address va pa
        (if pmp_check (csr_pmp cs) eff pa W4 AccStore then bv_add_Z pa 4 else pa)), sys.
      split; [destruct sys; reflexivity|].
      intros pre Hhart Hclint Hcache Hcontrols Hid.
      destruct (Hwalk_body pre Hhart Hclint Hcache Hcontrols Hid)
        as (translated & tpage & ttrans & tpost & Htranslated & Hdata_cache & Htranslated_clint
          & Hframe & Htranslated_id & Htranslated_pma & Hpage & Htranslate & Hpost).
      destruct (scalar_exact_board_clint_translated_w8_split_store_pmp_fault_pair
        va pa source cs priv tlb tlb' walk sys sys pre translated tpage ttrans tpost
        Hwindow Hwidth Hpa Hva Hactive Hplan Htranslation Hwalk Hdeny Htranslated_id
        Htranslated_pma (R_hart_pmp _ _ Htranslated) Hlegal Hpage Htranslate Hpost)
        as (trace & Hsource & Hbus & Hrun).
      exists translated, trace, []. split; [constructor|]. rewrite app_nil_r.
      refine (conj Htranslated (conj Hdata_cache (conj Htranslated_clint
              (conj _ (conj Hsource (conj Hbus Hrun)))))).
            intros q Hq _ _ _. exact (Hframe q Hq). }
  destruct (scalar_clint_narrow_split_store_pmp_cases pa W8 chunk cs eff)
    as [Hallow | (denied & Hidx & Hafter & Hbefore)].
  - exists va, sys. split; [destruct sys; reflexivity|].
    intros pre Hhart Hclint Hcache Hcontrols Hid.
    destruct (Hwalk_body pre Hhart Hclint Hcache Hcontrols Hid)
      as (translated & tpage & ttrans & tpost & Htranslated & Hdata_cache & Htranslated_clint
        & Hframe & Htranslated_id & Htranslated_pma & Hpage & Htranslate & Hpost).
    destruct (scalar_exact_board_clint_translated_narrow_split_store_device_fault_pair
      va pa W8 chunk source cs priv tlb tlb' walk sys sys pre translated tpage ttrans tpost
      Hscope Hva Hactive Hplan Htranslation Hwalk Hallow Htranslated_id
      Htranslated_pma (R_hart_pmp _ _ Htranslated) Hlegal Hpage Htranslate Hpost)
      as (trace & Hsource & Hbus & Hrun).
    exists translated, trace, [scalar_clint_window_store_fault_txn pa chunk source].
    split; [constructor; now apply (scalar_clint_window_split_first_range pa W8 chunk)|].
    refine (conj Htranslated (conj Hdata_cache (conj Htranslated_clint
            (conj _ (conj Hsource (conj Hbus Hrun)))))).
          intros q Hq _ _ _. exact (Hframe q Hq).
  - exists (scalar_fault_address va pa (bv_add_Z pa (Z.of_nat denied * width_bytes_Z chunk))), sys.
    split; [destruct sys; reflexivity|].
    intros pre Hhart Hclint Hcache Hcontrols Hid.
    destruct (Hwalk_body pre Hhart Hclint Hcache Hcontrols Hid)
      as (translated & tpage & ttrans & tpost & Htranslated & Hdata_cache & Htranslated_clint
        & Hframe & Htranslated_id & Htranslated_pma & Hpage & Htranslate & Hpost).
    destruct (scalar_exact_board_clint_translated_narrow_split_store_pmp_fault_pair
      va pa W8 chunk denied source cs priv tlb tlb' walk sys sys pre translated tpage ttrans tpost
      Hscope Hidx Hva Hactive Hplan Htranslation Hwalk Hbefore Hafter Htranslated_id
      Htranslated_pma (R_hart_pmp _ _ Htranslated) Hlegal Hpage Htranslate Hpost)
      as (trace & Hsource & Hbus & Hrun).
    exists translated, trace, []. split; [constructor|]. rewrite app_nil_r.
    refine (conj Htranslated (conj Hdata_cache (conj Htranslated_clint
            (conj _ (conj Hsource (conj Hbus Hrun)))))).
          intros q Hq _ _ _. exact (Hframe q Hq).
Qed.
