(** * Split CLINT load first-range faults from a checked source translation walk *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessSourceTranslation ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedFirstLoadRangeVirtual
  ScalarAccessTrapHandler ClockBridge PCBridge.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_clint_first_range_paged_load_fault_from_walk
    h sys s va pa w len second walk tlb' :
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
  let chunk := scalar_uniform_width pa len in
  let allowed := pmp_check (csr_pmp cs) eff pa chunk AccLoad in
  let suffix := if allowed then [scalar_clint_window_load_fault_txn pa chunk] else [] in
  let txns := walk ++ suffix in
  scalar_clint_window pa (Z.of_nat len) ->
  scalar_aligned_odd_range pa len = false ->
  (allowed = true -> scalar_clint_native_register_rejected pa chunk) ->
  is_aligned va w = false ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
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
  exists translated translate_trace trace,
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
      (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) translate_trace /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) translate_trace = walk /\
    sail_run handle (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem)
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated,
        scalar_fault_context true false va (Sail.zeros' 5), sail_pc translated)))
      (translated, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w txns
      (LoadFault ExcLoadAccessFault va tlb') /\
    bus_txns_step (bus_route_step board (MasterHart 0)) suffix sys sys /\
    bus_txns_step (bus_route_step board (MasterHart 0)) txns sys sys /\
    R_hart (set_tlb h tlb') translated /\
    R_scalar_direct_translation_cache tlb' translated.
Proof.
  intros cs priv tlb eff rom ram mem ai width chunk allowed suffix txns
    Hwindow Hnative Hreject Hmis Hplan Hactive
    Hsource Hram_walk Hwalk Hhart Hcache Hpaging Hsatp Hhartid Hregions Hhtif Huser Hsse Hpbmt
    Hlegal.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h s rom ram AccLoad
    va walk pa tlb' Hhart Hcache Hprofile Sv39PermLoad Huser Hsse Hpbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va s ram
      (scalar_exact_board_pte_pma_regions 0x80000000 0 s Hsize Hregions)
      (R_hart_pmp _ _ Hhart) Hlegal Hhtif) Hsource Hram_walk)
    as (translated & ttrans & Htranslate & Hwalk_trace & Htranslated & Hcache' & Hframe).
  pose proof (scalar_paging_registers_from_hart (set_tlb h tlb') translated eff
    Htranslated Hpaging Hsatp) as Hprofile'.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hprofile) as (tpage & Hpage).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff translated Hprofile') as (tfault & Hfault).
  rewrite Hactive in Hpage, Hfault.
  assert (Hhartid' : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0).
  { rewrite Hframe by discriminate. exact Hhartid. }
  assert (Hregions' : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Hframe by discriminate. exact Hregions. }
  assert (Hgva : Sail.access_is_gva ai = false).
  { unfold ai, Sail.access_is_gva. destruct eff; reflexivity. }
  destruct (scalar_exact_board_clint_first_range_virtual_load_fault
    va pa w len second cs priv tlb tlb' walk sys sys s translated ai tpage ttrans tfault
    Hmis Hactive Hplan Hsource Hwalk Hwindow Hnative Hreject eq_refl Hgva
    Hpage Htranslate Hfault Hhartid' Hregions' (R_hart_pmp _ _ Htranslated) Hlegal)
    as (trace & Hvirtual & Hload & Htail & Hbus).
  exists translated, ttrans, trace.
  exact (conj Htranslate (conj Hwalk_trace
    (conj Hvirtual (conj Hload (conj Htail (conj Hbus (conj Htranslated Hcache'))))))).
Qed.
