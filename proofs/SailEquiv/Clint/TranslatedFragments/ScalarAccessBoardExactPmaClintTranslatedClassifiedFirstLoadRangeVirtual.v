(** * Classified first-range faults of a split translated CLINT load *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv MemComposition
  SailPhysicalBus SailScalarPhysicalBus Sv39EquivPmpScan ScalarAccessFaultAddress
  ScalarAccessTrapHandler ClockBridge PCBridge ScalarAccessSourceGeometry
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedMisalignedLoadFirstSource
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintTranslatedFirstLoadRangeVirtual
  ScalarAccessBoardExactPmaClintTranslatedFirstLoadRangeNonstandardVirtual.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_classified_first_range_virtual_load_fault
    va pa w len second cs priv tlb tlb' walk sys sys' s translated ai tpage ttrans tfaultpage :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let mem' := mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') in
  let eff := effective_priv cs priv AccLoad in
  let chunk := scalar_uniform_width pa len in
  let allowed := pmp_check (csr_pmp cs) eff pa chunk AccLoad in
  let native := negb (scalar_aligned_odd_range pa len) in
  let suffix := if native && allowed then [scalar_clint_window_load_fault_txn pa chunk] else [] in
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys' ->
  scalar_clint_window pa (Z.of_nat len) ->
  (native = true -> allowed = true -> scalar_clint_native_register_rejected pa chunk) ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) true (s, mem) tpage ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (ST.AccessInfo_eff_privilege ai))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem') ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem') true (translated, mem') tfaultpage ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists trace,
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
      (s, mem)
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated,
        scalar_fault_context true false va (Sail.zeros' 5), sail_pc translated)))
      (translated, mem') trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w
      (walk ++ suffix) (LoadFault ExcLoadAccessFault va tlb') /\
    bus_txns_step bus suffix sys' sys' /\
    bus_txns_step bus (walk ++ suffix) sys sys'.
Proof.
  intros mem mem' eff chunk allowed native suffix Hmis Hactive Hplan Hsource Hwalk Hwindow Hreject
    Hpriv Hgva Hpage Htranslate Hfaultpage Hhart Hregions Hpmp Hlegal.
  destruct (scalar_aligned_odd_range pa len) eqn:Hodd.
  - destruct (scalar_exact_board_clint_first_range_nonstandard_virtual_load_fault
      va pa w len second cs priv tlb tlb' walk sys sys' s translated ai tpage ttrans tfaultpage
      Hmis Hactive Hplan Hsource Hwalk Hwindow Hodd Hpriv Hgva Hpage Htranslate Hfaultpage
      Hhart Hregions Hpmp Hlegal) as (trace & Hrun & Hsource_odd & Hbus_odd).
    assert (Hsuffix : suffix = []).
    { unfold suffix, native. first [reflexivity | now rewrite Hodd]. }
    exists trace. rewrite Hsuffix, app_nil_r.
    split; [exact Hrun|]. split; [exact Hsource_odd|].
    split; [constructor|exact Hbus_odd].
  - assert (Hnative : native = true).
    { unfold native. first [reflexivity | now rewrite Hodd]. }
    assert (Hsuffix : suffix = if allowed then [scalar_clint_window_load_fault_txn pa chunk] else []).
    { unfold suffix. now rewrite Hnative. }
    rewrite Hsuffix.
    exact (scalar_exact_board_clint_first_range_virtual_load_fault
      va pa w len second cs priv tlb tlb' walk sys sys' s translated ai tpage ttrans tfaultpage
      Hmis Hactive Hplan Hsource Hwalk Hwindow Hodd (Hreject Hnative) Hpriv Hgva Hpage Htranslate
      Hfaultpage Hhart Hregions Hpmp Hlegal).
Qed.
