(** * A translated SIG version word denied by PMP before any device request *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  HartStateEquiv ClockBridge PCBridge SailPhysicalBus SailScalarPhysicalBus Sv39EquivPmpScan
  ScalarAccessOrdinaryTrapHandler BoardMmioTrace
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedHighWordPmpFault
  ScalarAccessBoardExactPmaTranslatedMmioProjection.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_sig_version_load_fragment_pmp_fault
    cs priv tlb tlb' s translated sys va ai walk ttrans tfaultpage :
  let pa := scalar_sig_version_load_pa in
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let handle := sail_scalar_physical_effects board in
  let ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let eff := effective_priv cs priv AccLoad in
  let width := width_bytes_Z W4 in
  let ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) va in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated) in
  pmp_check (csr_pmp cs) eff pa W4 AccLoad = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step ram_bus walk ram ram ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tfaultpage ->
  exists trace,
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, 4%nat)]
      walk (LoadFault ExcLoadAccessFault va tlb') /\
    board_mmio_trace board walk = [] /\
    sail_run handle
      (Sail.translate_and_read_value (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (translated, mem) trace.
Proof.
  intros pa board cfg ram mem handle ram_bus eff width ctx outcome
    Hdeny Htable Hpriv Hgva Hpmp Hlegal Hsource Hram_walk Htranslate Hfaultpage.
  assert (Halign : is_aligned pa W4 = true) by reflexivity.
  assert (Hpma : pma_check_range cfg pa 4 AccLoad false false = Some pma_mmio_attrs)
    by reflexivity.
  destruct (scalar_exact_board_translated_high_word_pmp_fault
    cs priv tlb tlb' s translated sys va pa ai walk ttrans tfaultpage pma_mmio_attrs
    Hpriv Hgva Hsource Htranslate Hfaultpage Htable Hpmp Hlegal Halign Hdeny Hpma)
    as (trace & Hranges & Hrun).
  pose proof (scalar_exact_board_data_walk_projects_no_mmio cs priv tlb tlb'
    va pa AccLoad walk ram Hsource Hram_walk) as Hempty.
  exists trace. exact (conj Hranges (conj Hempty Hrun)).
Qed.
