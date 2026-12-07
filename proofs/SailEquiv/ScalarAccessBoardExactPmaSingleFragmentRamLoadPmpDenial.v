(** * Match a singleton paged LOAD denied by PMP inside the exact RAM range *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  HartStateEquiv ClockBridge PCBridge MemComposition RamChunks
  SailPhysicalBus SailScalarPhysicalBus Sv39EquivPmpScan
  ScalarAccessOrdinaryTrapHandler ScalarAccessBoardExactPma
  ScalarAccessSourceGeometry ScalarAccessMisalignedRam ScalarAccessSourceRamTrace
  ScalarAccessVirtualRead ScalarAccessBoardExactPmaTwoFragmentRamLoadLowPmpFault.

Import ListNotations.
Open Scope Z_scope.
Theorem scalar_exact_board_single_fragment_load_pmp_denied
    ram_size cs priv tlb tlb' s translated rom ram va pa fault w ai walk
    tpaging ttrans tfaultpage :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let eff := effective_priv cs priv AccLoad in
  let width := width_bytes_Z w in
  let target := scalar_fault_address va pa fault in
  let ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) target in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated) in
  0 < ram_size <= 0x80000000 ->
  is_aligned va w = false ->
  scalar_virtual_ranges true va w = [(va, width_bytes w)] ->
  translation_active cs eff = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = true ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccLoad pa (width_bytes w) pma_ram_attrs) = Some fault ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) true (s, mem) tpaging ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tfaultpage ->
  exists reads prefix_len trace,
    let data_bus := walk ++ reads in
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w data_bus
      (LoadFault ExcLoadAccessFault target tlb') /\
    bus_txns_step bus data_bus ram ram /\
    Forall scalar_ram_load_store_success data_bus /\
    flat_map data_read_bytes reads = addressed_bytes pa (mem_read_bytes ram pa prefix_len) /\
    (prefix_len <= width_bytes w)%nat /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (translated, mem) trace.
Proof.
  intros board cfg mem handle bus eff width target ctx outcome Hsize Hmisalign Hplan Hactive Htable Hhtif Hpriv
    Hgva Hpmp Hlegal Hrange Hdenied Hsource Hbus Hpaging Htranslate Hfaultpage.
  assert (Hlen : (1 <= width_bytes w <= 8)%nat) by (destruct w; cbv [width_bytes]; lia).
  destruct (ScalarAccessBoardExactPmaTwoFragmentRamLoadLowPmpFault.scalar_exact_board_load_fragment_pmp_denied_served
    ram_size cs priv tlb tlb' s translated rom ram va pa fault (width_bytes w) [] ai walk ttrans tfaultpage
    Hsize Hlen Htable Hhtif Hpriv Hgva Hpmp Hlegal Hrange Hdenied Hsource Hbus Htranslate Hfaultpage)
    as (reads & prefix_len & tfragment & Hranges & Hdata_bus & Hsuccess & Hbytes & Hprefix & Hfragment).
  destruct (sail_scalar_virtual_ranges_agree va true w) as (first & second & Hsplit & Hcomputed).
  assert (Hsingle : (true && (second >? 0))%bool = false).
  { rewrite Z.gtb_ltb. rewrite Hplan in Hcomputed. destruct (0 <? second); [discriminate Hcomputed|reflexivity]. }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists pre, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) pre).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpre as [pre Hpre].
  exists reads, prefix_len, (pre ++ tpaging ++ tfragment). split.
  - apply (proj2 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
      tlb va w (walk ++ reads) (LoadFault ExcLoadAccessFault target tlb') eq_refl Hmisalign)).
    change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w) (walk ++ reads)
      (LoadFault ExcLoadAccessFault target tlb')).
    rewrite Hactive, Hplan. exact Hranges.
  - split; [exact Hdata_bus|]. split; [exact Hsuccess|].
    split; [exact Hbytes|]. split; [exact Hprefix|].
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
