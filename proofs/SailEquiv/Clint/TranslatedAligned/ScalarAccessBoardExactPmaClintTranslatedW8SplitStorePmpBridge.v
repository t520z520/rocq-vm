(** * Paged W8 split CLINT stores preserve the walk at either PMP denial *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  PCBridge ClockBridge ScalarAccessOrdinaryTrapHandler ScalarAccessTrapHandler
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan
  ScalarAccessExecuteStore ScalarAccessFaultAddress ScalarAccessSourceGeometry
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintTranslatedW8SplitStore
  ScalarAccessBoardExactPmaClintTranslatedW8SplitStorePmpPhysical
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStoreVirtual.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_w8_split_store_pmp_fault_pair
    va pa (source : word64) cs priv tlb tlb' walk sys sys_walk pre translated
    tpage ttrans tpost :

  let before := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let after := mkSailPhysicalMemory (sys_rom sys_walk) (sys_ram sys_walk) in
  let eff := effective_priv cs priv AccStore in
  let first := pmp_check (csr_pmp cs) eff pa W4 AccStore in
  let second := pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore in
  let fault := if first then bv_add_Z pa 4 else pa in
  let target := scalar_fault_address va pa fault in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let context := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) target in
  scalar_clint_window pa 8 ->
  scalar_uniform_width pa 8%nat = W4 ->
  is_aligned pa W8 = false ->
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 8%nat)] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys_walk ->
  first = false \/ second = false ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (pre, before) true (pre, before) tpage ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, before) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, after) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, after) true (translated, after) tpost ->
  exists trace,
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 (word_to_le_bytes W8 source)
      walk (StoreFault ExcStoreAccessFault target [] tlb') /\
    bus_txns_step bus walk sys sys_walk /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) (8) (scalar_store_payload W8 source)
        (ST.Store ST.Data) ai false false false)
      (pre, before) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, context, sail_pc translated)))
      (translated, after) trace.
Proof.
  intros before after eff first second fault target ai context Hrange Hwidth Hpa Hva Hpaging Hplan
    Htranslation Hwalk Hdeny Hhart Hregions Hpmp Hlegal Hpage Htranslate Hpost.
  assert (Hea : exists tea,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) 8 (ST.AccessInfo_eff_privilege ai)
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (translated, after) (Values.Err (ST.Physaddr fault, ST.E_SAMO_Access_Fault tt))
      (translated, after) tea).
  { unfold fault. destruct first eqn:Hfirst.
    - assert (Hsecond : second = false) by (destruct Hdeny; congruence).
      exact (scalar_exact_board_clint_translated_w8_window_store_second_pmp_fault
        pa cs priv sys_walk translated Hrange Hpa Hwidth Hhart Hregions Hpmp Hlegal
        Hfirst Hsecond).
    - exact (scalar_exact_board_clint_translated_w8_physical_store_first_pmp_fault
        pa cs priv sys_walk translated Hrange Hwidth Hregions Hpmp Hlegal Hfirst). }
  destruct Hea as [tea Hea].
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  destruct (sail_clint_translated_narrow_split_store_pmp_ea_fault board va pa fault W8 source ai
    pre translated before after tpage ttrans tea tpost Hgva Hplan Hpage Htranslate Hea Hpost)
    as (trace & Hvirtual).
  exists trace. split; [|exact (conj Hwalk Hvirtual)].
  apply (scalar_exact_board_clint_translated_w8_split_store_pmp_denied
    va pa source cs priv tlb tlb' walk Hrange Hwidth Hva).
  - fold eff. now rewrite Hpaging.
  - exact Htranslation.
  - exact Hdeny.
Qed.
