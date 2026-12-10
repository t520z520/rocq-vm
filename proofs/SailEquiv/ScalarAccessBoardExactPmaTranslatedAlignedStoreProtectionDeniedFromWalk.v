(** * Actual page-table reads followed by a translated aligned store denied by PMA or PMP *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan Sv39EquivWalkRun
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation FenceEquiv
  ScalarAccessStoreMacro MemComposition ScalarAccessDirectTranslationCache
  ScalarAccessSourceBoardMacro BoardMmioTrace ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessOrdinaryTrapHandler ClockBridge PCBridge ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaTranslatedAlignedStorePmaDeniedFromWalk
  ScalarAccessBoardExactPmaTranslatedAlignedStorePmpDeniedFromWalk.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_aligned_store_protection_denied_from_walk
    va pa w (source : word64) h pre tlb' walk sys :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  is_aligned va w = true ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  (pma_check_range cfg pa (width_bytes_Z w) AccStore false false = None \/
   pmp_check (csr_pmp cs) eff pa w AccStore = false) ->
  R_hart h pre ->
  R_scalar_direct_translation_cache tlb pre ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 pre ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists translated ttrans trace,
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans = walk /\
    R_hart (set_tlb h tlb') translated /\
    R_scalar_direct_translation_cache tlb' translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r pre) /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w) (scalar_store_payload w source)
        (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)))
      (translated, mem) trace /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w source)
      walk (StoreFault ExcStoreAccessFault va [] tlb') /\
    bus_txns_step bus walk sys sys /\
    board_mmio_trace board walk = [].
Proof.
  intros cs priv tlb eff mem ai ctx Hva Hactive Htranslation Hram Hsingle
    Hdenied Hhart Hcache Hpaging Hsatp Hcontrols Hlegal.
  destruct (pma_check_range cfg pa (width_bytes_Z w) AccStore false false) as [attrs |] eqn:Hpma.
  - destruct Hdenied as [Hnone | Hdeny]; [discriminate Hnone |].
    exact (scalar_exact_board_translated_aligned_store_pmp_denied_from_walk
      va pa w source h pre tlb' walk sys attrs Hva Hactive Htranslation Hram Hsingle
      Hpma Hdeny Hhart Hcache Hpaging Hsatp Hcontrols Hlegal).
  - exact (scalar_exact_board_translated_aligned_store_pma_denied_from_walk
      va pa w source h pre tlb' walk sys Hva Hactive Htranslation Hram Hsingle
      Hpma Hhart Hcache Hpaging Hsatp Hcontrols Hlegal).
Qed.
