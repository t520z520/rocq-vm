(** * Paged CLINT split stores preserve the walk and the first rejected device write *)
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
  ScalarAccessExecuteStore ScalarAccessFaultAddress ScalarAccessGeometry ScalarAccessSourceGeometry
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaClintSplitWindowSource
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStore
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStoreDevicePhysical
  ScalarAccessBoardExactPmaClintTranslatedSplitStoreDeviceVirtual ScalarAccessBoardExactPmaClintNarrowWindowSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_narrow_split_store_device_fault_pair
    va pa w chunk (source : word64) cs priv tlb tlb' walk sys sys_walk pre translated
    tpage ttrans tpost :
  let txn := scalar_clint_window_store_fault_txn pa chunk source in
  let before := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let after := mkSailPhysicalMemory (sys_rom sys_walk) (sys_ram sys_walk) in
  let eff := effective_priv cs priv AccStore in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let context := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  scalar_clint_window_narrow_split pa w chunk ->
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, width_bytes w)] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys_walk ->
  (forall i, 0 <= i < Z.of_nat (scalar_clint_window_split_count w chunk) ->
    pmp_check (csr_pmp cs) eff (bv_add_Z pa (i * width_bytes_Z chunk)) chunk AccStore = true) ->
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
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w source)
      (walk ++ [txn]) (StoreFault ExcStoreAccessFault va [] tlb') /\
    bus_txns_step bus (walk ++ [txn]) sys sys_walk /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w) (scalar_store_payload w source)
        (ST.Store ST.Data) ai false false false)
      (pre, before) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, context, sail_pc translated)))
      (translated, after) trace.
Proof.
  intros txn before after eff ai context Hscope Hva Hpaging Hplan Htranslation Hwalk
    Hallow Hhart Hregions Hpmp Hlegal Hpage Htranslate Hpost.
  destruct (scalar_exact_board_clint_translated_narrow_split_store_device
    pa w chunk source cs priv sys_walk translated Hscope Hhart Hregions Hpmp Hlegal
    Hallow) as (tea & twrite & Hea & Hwrite).
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  pose proof (sail_scalar_fault_address_paged handle ai va pa pa (translated, after)
    tpost Hpost) as Haddress.
  unfold scalar_fault_address in Haddress.
  rewrite Z.sub_diag, bv_add_Z_0 in Haddress.
  destruct (sail_vmem_write_addr_single_fragment_value_fault board pre translated translated before after
    va pa pa va w source ai true tpage ttrans tea twrite tpost Hplan Hgva Hpage
    Htranslate Hea Hwrite Haddress) as (trace & Hvirtual).
  assert (Hsource_plan : scalar_virtual_ranges (translation_active cs eff) va w =
    [(va, width_bytes w)]) by now rewrite Hpaging.
  destruct (scalar_exact_board_clint_translated_narrow_split_store_rejected
    va pa w chunk source cs priv tlb tlb' walk sys sys_walk Hscope Hva Hsource_plan
    Htranslation Hwalk Hallow) as (Hsource & Hbus).
  exists trace. exact (conj Hsource (conj Hbus Hvirtual)).
Qed.
