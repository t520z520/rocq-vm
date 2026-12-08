(** * Paged stores stopped by PMP in their first CLINT virtual range *)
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
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreRangePhysical
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreRangeVirtual.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_first_range_store_pmp_fault_pair
    va pa w first denied (source : word64) cs priv tlb tlb' walk sys sys_walk pre translated
    tpage ttrans tpost :
  let width := width_bytes_Z w in
  let len := Z.to_nat first in
  let chunk := scalar_uniform_width pa len in
  let fault := bv_add_Z pa (Z.of_nat denied * width_bytes_Z chunk) in
  let target := scalar_fault_address va pa fault in
  let before := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let after := mkSailPhysicalMemory (sys_rom sys_walk) (sys_ram sys_walk) in
  let eff := effective_priv cs priv AccStore in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let context := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) target in
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first) ->
  scalar_clint_window pa first ->
  scalar_aligned_odd_range pa len = false ->
  (denied < len / width_bytes chunk)%nat ->
  is_aligned va w = false ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys_walk ->
  (forall i, (i < denied)%nat ->
    pmp_check (csr_pmp cs) eff (bv_add_Z pa (Z.of_nat i * width_bytes_Z chunk)) chunk AccStore = true) ->
  pmp_check (csr_pmp cs) eff fault chunk AccStore = false ->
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
      walk (StoreFault ExcStoreAccessFault target [] tlb') /\
    bus_txns_step bus walk sys sys_walk /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w) (scalar_store_payload w source)
        (ST.Store ST.Data) ai false false false)
      (pre, before) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, context, sail_pc translated)))
      (translated, after) trace.
Proof.
  intros width len chunk fault target before after eff ai context Hlength Hsplit Hrange Hnative
    Hidx Hva Hpaging Htranslation Hwalk Hbefore Hafter Hhart Hregions Hpmp Hlegal Hpage Htranslate Hpost.
  assert (Hlen : Z.of_nat len = first) by (unfold len; apply Z2Nat.id; lia).
  assert (Hlen_bound : (1 <= len <= 8)%nat).
  { assert (Hwidth : width <= 8)
      by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
    lia. }
  destruct (scalar_exact_board_clint_first_range_store_pmp_ea
    pa len denied cs priv sys_walk translated Hlen_bound ltac:(now rewrite Hlen)
    Hnative Hidx Hhart Hregions Hpmp Hlegal Hbefore Hafter) as (tea & Hea).
  rewrite Hlen in Hea.
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  destruct (sail_vmem_write_addr_two_fragments_low_announce_fault board va pa fault w first
    source ai pre translated before after tpage ttrans tea tpost Hgva Hlength Hsplit
    Hpage Htranslate Hea Hpost) as (trace & Hvirtual).
  exists trace. split; [|exact (conj Hwalk Hvirtual)].
  destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hcomputed & Hplan).
  fold width in Hcomputed. rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
  assert (Hsecond : (0 <? width - first) = true) by (apply Z.ltb_lt; lia).
  rewrite Hsecond in Hplan. change (true && true)%bool with true in Hplan.
  assert (Hoffset : forall i : nat,
    Z.of_nat (i * width_bytes chunk)%nat = Z.of_nat i * width_bytes_Z chunk).
  { intro i. apply Nat2Z.inj_mul. }
  assert (Hresult :
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w source)
      walk (StoreFault ExcStoreAccessFault target [] tlb') /\
    bus_txns_step bus walk sys sys_walk).
  { unfold target, fault. rewrite <- Hoffset.
    eapply (scalar_exact_board_clint_translated_first_store_range_pmp_denied
      va pa w len [(@SailStdpp.Operators_mwords.add_vec_int 64 va first, Z.to_nat (width - first))]
      denied source cs priv tlb tlb' walk sys sys_walk).
    - exact Hva.
    - exact Hpaging.
    - exact Hplan.
    - exact Htranslation.
    - exact Hwalk.
    - lia.
    - now rewrite Hlen.
    - exact Hnative.
    - exact Hidx.
    - intros i Hi. fold chunk. rewrite Hoffset. now apply Hbefore.
    - fold chunk. now rewrite Hoffset. }
  exact (proj1 Hresult).
Qed.
