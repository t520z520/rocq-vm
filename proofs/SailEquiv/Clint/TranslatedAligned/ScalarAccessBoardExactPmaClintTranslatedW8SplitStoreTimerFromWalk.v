(** * Paged stores committing one timer word before a second-word CLINT fault *)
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
  ClintEquiv_Profile ClintEquiv_TimerW4Store SailIrqUpdate.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_w8_split_store_timer_value_fault_from_walk
    timer va (source : word64) h pre tlb' walk sys :
  let route := Some timer in
  let pa := scalar_clint_w8_plus_four_load_addr route in
  let fault := scalar_clint_w8_plus_four_fault_addr route in
  let target := scalar_fault_address va pa fault in
  let written := scalar_clint_w8_plus_four_store_sys route sys source in
  let suffix := scalar_clint_w8_plus_four_store_txns route source in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let context := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) target in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 8%nat)] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore = true ->
  R_hart h pre ->
  R_clint_hart_zero (sys_clint sys) pre ->
  R_scalar_direct_translation_cache tlb pre ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 pre ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) pre = Z_to_bv 64 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists translated written_regs ttrans trace,
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans = walk /\
    sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
      (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans /\
    (forall q, q <> sail_tlb_reg -> ST.register_lookup q translated = ST.register_lookup q pre) /\
    R_hart (set_tlb h tlb') written_regs /\
    R_scalar_direct_translation_cache tlb' written_regs /\
    R_clint_hart_zero (sys_clint written) written_regs /\
    (forall q, q <> r_mtime -> q <> r_mtimecmp ->
      ST.register_lookup q written_regs = ST.register_lookup q translated) /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 (word_to_le_bytes W8 source)
      (walk ++ suffix) (StoreFault ExcStoreAccessFault target [] tlb') /\
    bus_txns_step bus (walk ++ suffix) sys written /\
    board_mmio_trace board walk = [] /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) 8 (scalar_store_payload W8 source)
        (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg written_regs, context, sail_pc written_regs)))
      (written_regs, mem) trace.
Proof.
  intros route pa fault target written suffix cs priv tlb eff mem ai context
    Hva Hactive Hplan Htranslation Hram Hsingle Hallow Hafter Hhart Hclint Hcache
    Hpaging Hsatp Hcontrols Hid Hlegal.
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
  assert (Hmmio : board_mmio_trace board walk = []).
  { pose proof (scalar_exact_board_translated_data_mmio_suffix cs priv tlb tlb' va pa AccStore
      walk [] (sys_ram sys) Htranslation Hram) as Hprojection.
    now rewrite app_nil_r in Hprojection. }
  assert (Htranslated_id : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0).
  { rewrite Hframe by discriminate. exact Hid. }
  assert (Htranslated_pma : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Hframe by discriminate. exact Hpma. }
  assert (Htranslated_clint : R_clint_hart_zero (sys_clint sys) translated).
  { destruct Hclint. constructor; rewrite Hframe by discriminate; assumption. }
  set (written_regs := sail_clint_timer_word_store_registers
    (scalar_clint_w8_plus_four_timer_compare timer) true (sys_clint sys) translated
    (scalar_store_payload W4 source)).
  assert (Hwritten_frame : forall q, q <> r_mtime -> q <> r_mtimecmp ->
      ST.register_lookup q written_regs = ST.register_lookup q translated).
  { intros q Htime Hcmp. unfold written_regs, sail_clint_timer_word_store_registers.
    destruct (scalar_clint_w8_plus_four_timer_compare timer);
      now apply register_lookup_set_other, register_beq_false_of_neq. }
  assert (Hwritten_hart : R_hart (set_tlb h tlb') written_regs).
  { eapply R_hart_frame_clint; [exact Htranslated|].
    intros q Htime Hcmp _. now apply Hwritten_frame. }
  assert (Hwritten_cache : R_scalar_direct_translation_cache tlb' written_regs).
  { apply (scalar_direct_cache_lookup_frame tlb' translated);
      [apply Hwritten_frame; discriminate|exact Hdata_cache]. }
  destruct (sail_scalar_is_vmem_active_board board mem cs eff pre Hprofile) as (tpage & Hpage).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff written_regs
    (scalar_paging_registers_from_hart (set_tlb h tlb') written_regs eff Hwritten_hart Hpaging Hsatp))
    as (tpost & Hpost).
  rewrite Hactive in Hpage, Hpost.
  pose proof (scalar_exact_board_data_walk_routes cs priv tlb tlb' va pa AccStore
    walk sys Hsingle Htranslation Hram) as Hwalk.
  destruct (scalar_exact_board_clint_translated_w8_split_store_timer_value_fault_pair
    timer va source cs priv tlb tlb' walk sys sys pre translated tpage ttrans
    tpost Hva Hactive Hplan Htranslation Hwalk Hallow Hafter Htranslated_clint
    Htranslated_id Htranslated_pma (R_hart_pmp _ _ Htranslated) Hlegal Hpage Htranslate Hpost)
    as (trace & Hsource & Hbus & Hrun & Hrelated).
  exists translated, written_regs, ttrans, trace.
  exact (conj Hptw (conj Htranslate (conj Hframe (conj Hwritten_hart (conj Hwritten_cache
    (conj Hrelated (conj Hwritten_frame (conj Hsource (conj Hbus (conj Hmmio Hrun)))))))))).
Qed.
