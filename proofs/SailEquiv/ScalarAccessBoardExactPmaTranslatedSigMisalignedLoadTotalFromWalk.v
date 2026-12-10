(** * Exact paired misaligned SIG load after an actual source walk *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv FenceEquiv
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessSourceTranslation ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaTranslatedSigMisalignedLoadFirstFaultVirtual ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultSource BoardMmioTrace
  ScalarAccessTrapHandler ClockBridge PCBridge ScalarAccessSourceGeometry
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStore
  ScalarAccessBoardExactPmaTranslatedSigMisalignedLoadCases
  ScalarAccessBoardExactPmaTranslatedSigMisalignedLoadFirstFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedSigPlatformLoadSource
  ScalarAccessBoardExactPmaTranslatedSigPlatformSplitLoadSource
  ScalarAccessBoardExactPmaTranslatedSigPlatformSplitLoadFromWalk
  ScalarAccessBoardExactPmaTranslatedSigPlatformSplitLoadPmpFromWalk.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_sig_misaligned_load_total_from_walk
    h sys s va pa w walk tlb' :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let width := width_bytes_Z w in
  let chunk := scalar_uniform_width pa (width_bytes w) in
  let allow := pmp_check (csr_pmp cs) eff pa chunk AccLoad in
  is_aligned va w = false ->
  range_contains sail_sig_base sail_sig_size pa w = true ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  bus_txns_step (bus_route_step board (MasterHart 0)) walk sys sys ->
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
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
  exists fault suffix translated translate_trace trace,
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
      (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) translate_trace /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) translate_trace = walk /\
    sail_run handle (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated,
        scalar_address_exception_context (ST.E_Load_Access_Fault tt) fault, sail_pc translated))) (translated, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w (walk ++ suffix)
      (LoadFault ExcLoadAccessFault fault tlb') /\
    bus_txns_step (bus_route_step board (MasterHart 0)) (walk ++ suffix) sys sys /\
    board_mmio_trace board (walk ++ suffix) =
      suffix /\
    R_hart (set_tlb h tlb') translated /\
    R_scalar_direct_translation_cache tlb' translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r s).
Proof.
  intros cs priv tlb eff rom ram mem ai width chunk allow Halign Hrange Hactive
    Hsource Hram_walk Hwalk Hhart Hcache Hpaging Hsatp Hhartid Hregions Hhtif Huser Hsse Hpbmt Hlegal.
  pose proof (scalar_exact_board_translated_alignment_eq cs priv AccLoad tlb va walk pa tlb' w
    Hsource) as Halignment.
  rewrite Halign in Halignment.
  destruct (scalar_exact_board_sig_misaligned_load_cases cs priv pa w Halignment) as
    [Hfirst | (Hw & Hpa & Hallow)].
  - exists va, (if allow then [scalar_sig_load_rejected_txn pa chunk] else []).
    exact (scalar_exact_board_sig_misaligned_load_first_fault_from_walk h sys s va pa w walk tlb'
      Halign Hrange Hfirst Hactive Hsource Hram_walk Hwalk Hhart Hcache Hpaging Hsatp
      Hhartid Hregions Hhtif Huser Hsse Hpbmt Hlegal).
  - subst w pa.
    exists (bv_add_Z va 4).
    destruct (pmp_check (csr_pmp cs) eff scalar_sig_platform_split_high_pa W4 AccLoad) eqn:Hafter.
    + exists (scalar_sig_platform_split_load_suffix true).
      exact (scalar_exact_board_sig_platform_split_load_device_fault_from_walk h sys s va walk tlb'
        Hactive Hsource Hram_walk Hwalk Hhart Hcache Hpaging Hsatp Hhartid Hregions
        Hhtif Huser Hsse Hpbmt Hlegal Hallow Hafter).
    + exists (scalar_sig_platform_split_load_suffix false).
      exact (scalar_exact_board_sig_platform_split_load_pmp_fault_from_walk h sys s va walk tlb'
        Hactive Hsource Hram_walk Hwalk Hhart Hcache Hpaging Hsatp Hhartid Hregions
        Hhtif Huser Hsse Hpbmt Hlegal Hallow Hafter).
Qed.
