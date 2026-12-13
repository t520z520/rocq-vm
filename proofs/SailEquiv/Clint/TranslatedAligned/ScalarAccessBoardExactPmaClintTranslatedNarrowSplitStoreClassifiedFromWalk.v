(** * Exact paged split CLINT store fault classification for one virtual range *)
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
  ScalarAccessBoardExactPmaClintSplitWindowSource ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaClintNarrowSplitStoreClassify
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStorePmpFromWalk
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStoreDeviceFromWalk.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_narrow_split_store_fault_cases_from_walk
    va pa w chunk (source : word64) h pre tlb' walk sys :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let txn := scalar_clint_window_store_fault_txn pa chunk source in

  scalar_clint_window_narrow_split pa w chunk ->
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, width_bytes w)] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  R_hart h pre ->
  R_scalar_direct_translation_cache tlb pre ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 pre ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) pre = Z_to_bv 64 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists translated ttrans trace fault suffix projected,
    ((fault = va /\ suffix = [txn] /\
      projected = [(BusStore pa chunk
        (mmio_store_word chunk (le_bytes_to_word64 (word_to_le_bytes chunk source))), BusFault)]) \/
     (suffix = [] /\ projected = [])) /\
    board_mmio_trace board (walk ++ suffix) = projected /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans = walk /\
    R_hart (set_tlb h tlb') translated /\
    R_scalar_direct_translation_cache tlb' translated /\
    sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
      (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w source)
      (walk ++ suffix) (StoreFault ExcStoreAccessFault fault [] tlb') /\
    bus_txns_step bus (walk ++ suffix) sys sys /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w) (scalar_store_payload w source)
        (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated,
        scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault, sail_pc translated)))
      (translated, mem) trace.
Proof.
  intros cs priv tlb eff mem ai txn Hscope Hva Hactive Hplan Htranslation Hram
    Hsingle Hhart Hcache Hpaging Hsatp Hcontrols Hid Hlegal.
  destruct (scalar_clint_narrow_split_store_pmp_cases pa w chunk cs eff)
    as [Hallow | (denied & Hidx & Hafter & Hbefore)].
  - destruct (scalar_exact_board_clint_translated_narrow_split_store_device_fault_from_walk
      va pa w chunk source h pre tlb' walk sys Hscope Hva Hactive Hplan Htranslation Hram
      Hsingle Hallow Hhart Hcache Hpaging Hsatp Hcontrols Hid Hlegal)
      as (translated & ttrans & trace & Hptw & Hrelated & Hcache' & Htranslate & Hsource & Hbus & Hwalk & Hrun).
    exists translated, ttrans, trace, va, [txn],
      [(BusStore pa chunk (mmio_store_word chunk (le_bytes_to_word64 (word_to_le_bytes chunk source))), BusFault)].
    split; [now left |]. split.
    + change (board_mmio_trace board walk = []) in Hwalk.
      rewrite board_mmio_trace_app, Hwalk. unfold txn, scalar_clint_window_store_fault_txn.
      apply scalar_exact_board_clint_singleton_store_projection.
      now apply (scalar_clint_window_split_first_range pa w chunk).
    + exact (conj Hptw (conj Hrelated (conj Hcache' (conj Htranslate (conj Hsource (conj Hbus Hrun)))))).
  - destruct (scalar_exact_board_clint_translated_narrow_split_store_pmp_fault_from_walk
      va pa w chunk denied source h pre tlb' walk sys Hscope Hidx Hva Hactive Hplan
      Htranslation Hram Hsingle Hbefore Hafter Hhart Hcache Hpaging Hsatp Hcontrols Hid Hlegal)
      as (translated & ttrans & trace & Hptw & Hrelated & Hcache' & Htranslate & Hsource & Hbus & Hwalk & Hrun).
    exists translated, ttrans, trace,
      (scalar_fault_address va pa (bv_add_Z pa (Z.of_nat denied * width_bytes_Z chunk))), [], [].
    split; [now right |]. rewrite app_nil_r.
    exact (conj Hwalk (conj Hptw (conj Hrelated (conj Hcache' (conj Htranslate
      (conj Hsource (conj Hbus Hrun))))))).
Qed.
