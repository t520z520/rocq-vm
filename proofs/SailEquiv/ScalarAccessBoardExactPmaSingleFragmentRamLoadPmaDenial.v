(** * Match a singleton misaligned paged LOAD denied by the exact PMA table *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  HartStateEquiv ClockBridge PCBridge MemComposition
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed Sv39EquivPmpScan ScalarAccessPmpScan
  ScalarAccessFaultAddress ScalarAccessTrapHandler ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessSailPmaFault ScalarAccessPmaRangeComposition ScalarAccessVirtualPmaDenial
  ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad ScalarAccessMisalignedRam
  ScalarAccessVirtualReadSplitFault ScalarAccessSourceRamTrace.

From RocqVMProofs.SailEquiv Require Import ScalarAccessVirtualRead ScalarAccessBoardExactPmaLoadFragmentDenial.

Import ListNotations.
Open Scope Z_scope.
Theorem scalar_exact_board_single_fragment_load_pma_denied
    ram_size cs priv tlb tlb' s translated rom ram va pa w ai walk
    tpaging ttrans tfaultpage :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let eff := effective_priv cs priv AccLoad in
  let width := width_bytes_Z w in
  let ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) va in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated) in
  0 < ram_size <= 0x80000000 ->
  is_aligned va w = false ->
  scalar_virtual_ranges true va w = [(va, width_bytes w)] ->
  translation_active cs eff = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pma_check_range cfg pa width AccLoad false false = None ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) true (s, mem) tpaging ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tfaultpage ->
  exists trace,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w walk (LoadFault ExcLoadAccessFault va tlb') /\
    bus_txns_step bus walk ram ram /\
    Forall scalar_ram_load_store_success walk /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (translated, mem) trace.
Proof.
  intros board cfg mem handle bus eff width ctx outcome Hsize Hmisalign Hplan Hactive Htable Hpriv
    Hgva Hpmp Hlegal Hpma Hsource Hbus Hpaging Htranslate Hfaultpage.
  assert (Hwidth : 0 < width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  destruct (scalar_exact_board_load_fragment_pma_denied
    ram_size cs priv tlb tlb' s translated rom ram va pa (width_bytes w) [] ai walk ttrans tfaultpage
    Hsize Hwidth Htable Hpriv Hgva Hpmp Hlegal Hpma Hsource Htranslate Hfaultpage)
    as (tfragment & Hranges & Hsuccess & Hfragment).
  destruct (sail_scalar_virtual_ranges_agree va true w) as (first & second & Hsplit & Hcomputed).
  assert (Hsingle : (true && (second >? 0))%bool = false).
  { rewrite Z.gtb_ltb. rewrite Hplan in Hcomputed. destruct (0 <? second); [discriminate Hcomputed|reflexivity]. }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists pre, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) pre).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpre as [pre Hpre].
  exists (pre ++ tpaging ++ tfragment). split.
  - apply (proj2 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
      tlb va w walk (LoadFault ExcLoadAccessFault va tlb') eq_refl Hmisalign)).
    change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w) walk
      (LoadFault ExcLoadAccessFault va tlb')).
    rewrite Hactive, Hplan. exact Hranges.
  - split; [exact Hbus|]. split; [exact Hsuccess|].
    eapply sail_vmem_read_addr_single_fragment_fault with
      (priv := current) (first := first) (second := second)
      (tpriv := pre) (tpaging := tpaging) (ttranslate := tfragment).
    + intros T e [regs memory]. reflexivity.
    + exact Hpre.
    + apply MemComposition.memory_trigger_before_disabled.
    + reflexivity.
    + exact Hsplit.
    + exact Hsingle.
    + exact Hpaging.
    + exact Hfragment.
Qed.
