(** * Paged stores rejected by a device in their first CLINT virtual range *)
From Stdlib Require Import List ZArith Lia.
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
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaClintSplitWindowSource
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreRange
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder ScalarAccessVirtualWrite
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreRangeDevicePhysical
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreRangeDeviceVirtual.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_first_range_store_device_fault_pair
    va pa w len rest (source : word64) cs priv tlb tlb' walk sys sys_walk pre translated
    tpage ttrans tpost :
  let width := width_bytes_Z w in
  let first := Z.of_nat len in
  let chunk := scalar_uniform_width pa len in
  let payload := le_bytes_to_word64 (firstn (width_bytes chunk) (firstn len (word_to_le_bytes w source))) in
  let txn := (BusStore pa chunk payload, BusFault) in
  let before := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let after := mkSailPhysicalMemory (sys_rom sys_walk) (sys_ram sys_walk) in
  let eff := effective_priv cs priv AccStore in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let context := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first) ->
  scalar_virtual_ranges true va w = (va, len) :: rest ->
  scalar_clint_window pa first ->
  (width_bytes chunk <= len)%nat ->
  scalar_aligned_odd_range pa len = false ->
  scalar_clint_native_register_rejected pa chunk ->
  is_aligned va w = false ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys_walk ->
  (forall i, (i < len / width_bytes chunk)%nat ->
    pmp_check (csr_pmp cs) eff (bv_add_Z pa (Z.of_nat i * width_bytes_Z chunk)) chunk AccStore = true) ->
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
      (Sail.vmem_write_addr (ST.Virtaddr va) width (scalar_store_payload w source)
        (ST.Store ST.Data) ai false false false)
      (pre, before) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, context, sail_pc translated)))
      (translated, after) trace.
Proof.
  intros width first chunk payload txn before after eff ai context Hlength Hsplit Hplan Hrange Hfits
    Hnative Hreject Hva Hpaging Htranslation Hwalk Hpermit Hhart Hregions Hpmp Hlegal Hpage Htranslate Hpost.
  assert (Hwidth : width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hlen : (1 <= len <= 8)%nat) by (unfold first in *; lia).
  set (data := scalar_virtual_store_piece width (scalar_store_payload w source) 0 first).
  destruct (scalar_exact_board_clint_first_range_store_device_fault
    pa len data cs priv sys_walk translated Hlen Hrange Hnative Hreject Hhart Hregions Hpmp
    Hlegal Hpermit) as (tea & tchecked & Hea & Hchecked).
  assert (Hvalue : exists twrite,
    sail_run handle (Sail.mem_write_value (ST.Physaddr pa) first data
      (ST.AccessInfo_eff_privilege ai) (ST.Store ST.Data) ST.PBMT_PMA false false false)
    (translated, after) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt))
    (translated, after) twrite).
  { unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
    exists (tchecked ++ []).
    eapply sail_run_bind; [exact Hchecked|]. constructor. }
  destruct Hvalue as (twrite & Hwrite).
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  destruct (sail_vmem_write_addr_two_fragments_low_value_fault board va pa pa w first
    source ai pre translated before after tpage ttrans tea twrite tpost Hgva Hlength Hsplit
    Hpage Htranslate Hea Hwrite Hpost) as (trace & Hvirtual).
  assert (Htarget : scalar_fault_address va pa pa = va).
  { unfold scalar_fault_address. now rewrite Z.sub_diag, bv_add_Z_0. }
  rewrite Htarget in Hvirtual.
  destruct (scalar_exact_board_clint_translated_first_store_range_device_rejected
    va pa w len rest source cs priv tlb tlb' walk sys sys_walk Hva Hpaging Hplan
    Htranslation Hwalk Hrange Hfits Hnative Hreject) as (Hsource & Hroute).
  { intros i Hi. rewrite Nat2Z.inj_mul. now apply Hpermit. }
  exists trace. exact (conj Hsource (conj Hroute Hvirtual)).
Qed.
