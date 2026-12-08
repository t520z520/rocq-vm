(** * Paired aligned translated CLINT store access-fault runs *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions decidable.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan PCBridge ClockBridge MemComposition
  ScalarAccessPaging ScalarAccessExecuteStore ScalarAccessTrapHandler ScalarAccessOrdinaryTrapHandler
  ScalarAccessFaultAddress ScalarAccessDataPmaAccess ScalarAccessAlignedStorePmpRun
  ScalarAccessTranslatedAlignment ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaClintApertureEdges
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAlignedStore
  ScalarAccessBoardExactPmaClintTranslatedAlignedStorePhysical
  ScalarAccessBoardExactPmaClintTranslatedAlignedStoreVirtual.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_aligned_store_fault_pair
    va pa w (source : word64) cs priv tlb tlb' walk sys sys_walk pre translated tpage ttrans tpost :
  let mem := mkSailPhysicalMemory (sys_rom sys_walk) (sys_ram sys_walk) in
  let eff := effective_priv cs priv AccStore in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let paged := translation_active cs eff in
  let allowed := pmp_check (csr_pmp cs) eff pa w AccStore in
  let context := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  let data_trace := if allowed then [scalar_clint_window_store_fault_txn pa w source] else [] in
  is_aligned va w = true ->
  bv_unsigned pa < 0x020C0000 ->
  0x02000000 < bv_unsigned pa + width_bytes_Z w ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys_walk ->
  (allowed = false \/ scalar_clint_native_register_rejected pa w) ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (pre, mem) paged (pre, mem) tpage ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) paged (translated, mem) tpost ->
  exists trace,
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w source)
      (walk ++ data_trace) (StoreFault ExcStoreAccessFault va [] tlb') /\
    bus_txns_step bus (walk ++ data_trace) sys sys_walk /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w) (scalar_store_payload w source)
        (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, context, sail_pc translated)))
      (translated, mem) trace.
Proof.
  intros mem eff ai paged allowed context data_trace Hva Hstart Hend Htranslation Hwalk
    Hfault Hhart Hregions Hpmp Hlegal Hpage Htranslate Hpost.
  pose proof (translate_addr_direct_success_preserves_alignment cfg cs tlb priv AccStore va walk pa tlb' w
    Htranslation Hva) as Hpa.
  assert (Hwidth : 0 < width_bytes_Z w <= 8) by (destruct w; cbv [width_bytes_Z width_bytes]; lia).
  assert (Hwindow : scalar_clint_window pa (width_bytes_Z w)).
  { destruct (scalar_clint_aperture_intersection_cases pa (width_bytes_Z w) ltac:(lia) Hstart Hend)
      as [Hinside | Hedge]; [exact Hinside|].
    pose proof (scalar_clint_aperture_edge_crossing_unaligned pa w Hedge) as Hbad.
    congruence. }
  assert (Haddr : exists trace, sail_run handle
    (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr pa) (ST.Physaddr pa))
    (translated, mem) va (translated, mem) trace).
  { unfold paged in Hpost.
    destruct (translation_active cs eff) eqn:Hpaged.
    - exists tpost.
      pose proof (sail_scalar_fault_address_paged handle ai va pa pa (translated, mem)
        tpost Hpost) as Hfaultaddr.
      unfold scalar_fault_address in Hfaultaddr. now rewrite Z.sub_diag, bv_add_Z_0 in Hfaultaddr.
    - assert (Hbare : pa = va).
      { inversion Htranslation; subst; [reflexivity| |].
        all: match goal with
        | Hactive : translation_active _ _ = true |- _ =>
            assert (Hnot : translation_active cs eff <> true) by congruence;
            exact (False_rect _ (Hnot Hactive))
        end. }
      subst pa. exact (sail_bare_aligned_store_fault_address board translated mem ai va tpost Hpost). }
  destruct Haddr as [taddr Haddr].
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  pose proof (scalar_exact_board_clint_translated_aligned_store va pa w source cs priv tlb tlb' walk sys sys_walk
    Hva Hstart Hend Htranslation Hwalk) as Hsource.
  destruct allowed eqn:Hallow.
  - assert (Hreject : scalar_clint_native_register_rejected pa w) by (destruct Hfault; congruence).
    assert (Hrem : Z.rem (bv_unsigned pa) (width_bytes_Z w) = 0).
    { rewrite Z.rem_mod_nonneg.
      - unfold is_aligned in Hpa. exact (bool_decide_eq_true_1 _ Hpa).
      - pose proof (bv_unsigned_in_range 64 pa); lia.
      - lia. }
    destruct (scalar_exact_board_clint_native_window_checked_store_device_fault pa w source cs priv sys_walk translated
      Hreject Hwindow Hrem Hhart Hregions Hpmp Hlegal Hallow) as (tea & twrite & Hea & Hwrite).
    destruct (scalar_exact_board_clint_translated_aligned_rejected_store_run pre translated mem mem va pa w source ai
      paged tpage ttrans tea twrite taddr Hva Hgva Hpage Htranslate Hea Hwrite Haddr)
      as (trace & Hrun).
    exists trace. split; [|split; [|exact Hrun]].
    all: cbv beta iota zeta in Hsource; fold eff in Hsource.
    all: unfold scalar_clint_native_register_rejected in Hreject.
    all: unfold allowed in Hallow; rewrite Hallow, Hreject in Hsource.
    all: unfold data_trace, allowed, scalar_clint_window_store_fault_txn; try rewrite Hallow.
    + exact (proj1 Hsource).
    + exact (proj2 Hsource).
  - assert (Hpma : pma_check_range cfg pa (width_bytes_Z w) AccStore false false = Some pma_mmio_attrs).
    { apply scalar_clint_window_pma; [lia|exact Hwindow|now right]. }
    assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
    destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 translated true pa
      (width_bytes_Z w) Hsize Hregions Hwidth) as (tpma & Hpma_run).
    assert (Hallowed_pma : scalar_data_pma_allows translated true pa (width_bytes_Z w)).
    { exists tpma.
      change (pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
        pa (width_bytes_Z w) AccStore false false = Some pma_mmio_attrs) in Hpma.
      cbv beta iota zeta in Hpma_run. now rewrite Hpma in Hpma_run. }
    destruct (sail_aligned_store_pmp_denied_from_board board (sys_rom sys_walk) (sys_ram sys_walk)
      cs translated eff pa w Hpa Hallowed_pma Hpmp Hlegal Hallow) as [tea Hea].
    destruct (sail_vmem_write_aligned_store_pmp_denied board pre translated (sys_rom sys_walk) (sys_ram sys_walk)
      va pa w (scalar_store_payload w source) ai paged tpage ttrans tea taddr Hva Hgva Hpage Htranslate Hea Haddr)
      as [trace Hrun].
    exists trace. split; [|split; [|exact Hrun]].
    all: cbv beta iota zeta in Hsource; fold eff in Hsource.
    all: unfold allowed in Hallow; rewrite Hallow in Hsource.
    all: unfold data_trace, allowed; try rewrite Hallow.
    + exact (proj1 Hsource).
    + exact (proj2 Hsource).
Qed.
