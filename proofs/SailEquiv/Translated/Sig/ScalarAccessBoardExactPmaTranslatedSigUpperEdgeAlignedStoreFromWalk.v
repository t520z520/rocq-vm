(** * Actual translated aligned store denial at the upper SIG edge

    Specializes the generic PMA-denied FromWalk provider to the exact
    first physical byte above the SIG aperture. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv
  Sv39EquivPmpScan Sv39EquivWalkRun FenceEquiv ClockBridge PCBridge
  ScalarAccessDirectTranslationCache ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessSourceBoardMacro ScalarAccessOrdinaryTrapHandler ScalarAccessExecuteStore
  ScalarAccessStoreMacro BoardMmioTrace
  ScalarAccessBoardExactPmaTranslatedAlignedStorePmaDeniedFromWalk
  ScalarAccessBoardExactPmaTranslatedSigUpperEdgeAlignedStoreSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition upper_sig_edge : paddr := Z_to_bv 64 0x0C000020.

Theorem scalar_exact_board_translated_sig_upper_edge_aligned_store_denied_from_walk
    va w (source : word64) h pre tlb' walk sys :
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
  translate_addr_direct (board_to_platform_cfg
      (sail_rva20s64_board_config 0x80000000) 0)
    cs tlb priv AccStore va walk (TransOk upper_sig_edge tlb') ->
  bus_txns_step
    (ram_bus_step
      (vb_ram_base (sail_rva20s64_board_config 0x80000000))
      (vb_ram_size (sail_rva20s64_board_config 0x80000000)))
    walk (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  R_hart h pre ->
  R_scalar_direct_translation_cache tlb pre ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 pre ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists translated ttrans trace,
    Sv39EquivWalkRun.ptw_read_txns
      (vb_ram_base (sail_rva20s64_board_config 0x80000000))
      (vb_ram_size (sail_rva20s64_board_config 0x80000000)) ttrans = walk /\
    R_hart (set_tlb h tlb') translated /\
    R_scalar_direct_translation_cache tlb' translated /\
    (forall r, r <> sail_tlb_reg ->
      ST.register_lookup r translated = ST.register_lookup r pre) /\
    sail_run (sail_scalar_physical_effects
        (sail_rva20s64_board_config 0x80000000))
      (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w)
        (scalar_store_payload w source) (ST.Store ST.Data) ai false false false)
      (pre, mem)
      (Values.Err (ST.Trap
        (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)))
      (translated, mem) trace /\
    store_scalar_using translate_addr_direct
      (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
      cs priv [] tlb va w (word_to_le_bytes w source) walk
      (StoreFault ExcStoreAccessFault va [] tlb') /\
    bus_txns_step (bus_route_step (sail_rva20s64_board_config 0x80000000)
      (MasterHart 0)) walk sys sys /\
    board_mmio_trace (sail_rva20s64_board_config 0x80000000) walk = [].
Proof.
  intros cs priv tlb eff mem ai ctx Halign Hactive Htranslate Hwalk Hsingle
    Hhart Hcache Hpaging Hsatp Hcontrols Hlegal.
  assert (Hdeny : pma_check_range
      (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
      upper_sig_edge (width_bytes_Z w) AccStore false false = None).
  { exact (scalar_exact_board_sig_upper_edge_aligned_store_denied w). }
  exact (scalar_exact_board_translated_aligned_store_pma_denied_from_walk
    va upper_sig_edge w source h pre tlb' walk sys
    Halign Hactive Htranslate Hwalk Hsingle Hdeny Hhart Hcache Hpaging Hsatp
    Hcontrols Hlegal).
Qed.
