(** * Exact aligned CLINT store fault replay from a served source translation *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus FenceEquiv HartStateEquiv PmpEquiv Sv39EquivPmpScan ClockBridge PCBridge MemComposition
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation ScalarAccessExecuteStore ScalarAccessTrapHandler ScalarAccessOrdinaryTrapHandler
  ScalarAccessDirectTranslationCache ScalarAccessSourceTranslation Sv39EquivWalkBody Sv39EquivWalkRun
  ScalarAccessBoardTranslationProfile ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardRamRoute ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAlignedStoreFaultBridge.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_aligned_store_fault_from_walk_framed
    va pa w (source : word64) h pre tlb' walk sys :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let allowed := pmp_check (csr_pmp cs) eff pa w AccStore in
  let context := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  let data_trace := if allowed then [scalar_clint_window_store_fault_txn pa w source] else [] in
  is_aligned va w = true ->
  bv_unsigned pa < 0x020C0000 ->
  0x02000000 < bv_unsigned pa + width_bytes_Z w ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk (sys_ram sys) (sys_ram sys) ->
  bus_txns_step bus walk sys sys ->
  (allowed = false \/ scalar_clint_native_register_rejected pa w) ->
  R_hart h pre ->
  R_scalar_direct_translation_cache tlb pre ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 pre ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) pre = Z_to_bv 64 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists translated ttrans trace,
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans = walk /\
    R_hart (set_tlb h tlb') translated /\
    R_scalar_direct_translation_cache tlb' translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r pre) /\
    sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
      (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w source)
      (walk ++ data_trace) (StoreFault ExcStoreAccessFault va [] tlb') /\
    bus_txns_step bus (walk ++ data_trace) sys sys /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w) (scalar_store_payload w source)
        (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, context, sail_pc translated)))
      (translated, mem) trace.
Proof.
  intros cs priv tlb eff mem ai allowed context data_trace Hva Hstart Hend Htranslation Hram Hwalk
    Hfault Hhart Hcache Hpaging Hsatp Hcontrols Hid Hlegal.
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
  destruct (sail_scalar_is_vmem_active_board board mem cs eff pre Hprofile) as (tpage & Hpage).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff translated
    (scalar_paging_registers_from_hart (set_tlb h tlb') translated eff Htranslated Hpaging Hsatp))
    as (tpost & Hpost).
  destruct (scalar_exact_board_clint_translated_aligned_store_fault_pair va pa w source cs priv tlb tlb'
    walk sys sys pre translated tpage ttrans tpost Hva Hstart Hend Htranslation Hwalk Hfault
    Htranslated_id Htranslated_pma (R_hart_pmp _ _ Htranslated) Hlegal Hpage Htranslate Hpost)
    as (trace & Hsource & Hbus & Hrun).
  exists translated, ttrans, trace.
  exact (conj Hptw (conj Htranslated (conj Hdata_cache (conj Hframe (conj Htranslate (conj Hsource (conj Hbus Hrun))))))).
Qed.

Theorem scalar_exact_board_clint_translated_aligned_store_fault_from_walk
    va pa w (source : word64) h pre tlb' walk sys :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let allowed := pmp_check (csr_pmp cs) eff pa w AccStore in
  let context := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  let data_trace := if allowed then [scalar_clint_window_store_fault_txn pa w source] else [] in
  is_aligned va w = true ->
  bv_unsigned pa < 0x020C0000 ->
  0x02000000 < bv_unsigned pa + width_bytes_Z w ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk (sys_ram sys) (sys_ram sys) ->
  bus_txns_step bus walk sys sys ->
  (allowed = false \/ scalar_clint_native_register_rejected pa w) ->
  R_hart h pre ->
  R_scalar_direct_translation_cache tlb pre ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 pre ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) pre = Z_to_bv 64 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists translated ttrans trace,
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans = walk /\
    R_hart (set_tlb h tlb') translated /\
    R_scalar_direct_translation_cache tlb' translated /\
    sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
      (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w source)
      (walk ++ data_trace) (StoreFault ExcStoreAccessFault va [] tlb') /\
    bus_txns_step bus (walk ++ data_trace) sys sys /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w) (scalar_store_payload w source)
        (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, context, sail_pc translated)))
      (translated, mem) trace.
Proof.
  intros cs priv tlb eff mem ai allowed context data_trace Hva Hstart Hend Htranslation Hram Hwalk
    Hfault Hhart Hcache Hpaging Hsatp Hcontrols Hid Hlegal.
  destruct (scalar_exact_board_clint_aligned_store_fault_from_walk_framed
    va pa w source h pre tlb' walk sys Hva Hstart Hend Htranslation Hram Hwalk Hfault
    Hhart Hcache Hpaging Hsatp Hcontrols Hid Hlegal)
    as (translated & ttrans & trace & Hptw & Hrelated & Hcache' & _ & Htranslate & Hsource & Hbus & Hrun).
  exists translated, ttrans, trace.
  exact (conj Hptw (conj Hrelated (conj Hcache' (conj Htranslate (conj Hsource (conj Hbus Hrun)))))).
Qed.
