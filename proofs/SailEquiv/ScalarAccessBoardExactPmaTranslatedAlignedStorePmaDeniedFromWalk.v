(** * Actual page-table reads followed by a translated aligned store denied by PMA *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan Sv39EquivWalkRun
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation FenceEquiv
  ScalarAccessBoardExactPma ScalarAccessExecuteStore ScalarAccessDirectTranslationCache
  ScalarAccessStoreMacro MemComposition
  ScalarAccessSourceTranslation ScalarAccessSourceBoardMacro RamChunks BoardMmioTrace Sv39EquivWalkBody
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaTranslatedAlignedStorePmaDeniedSource
  ScalarAccessBoardExactPmaStoreFragmentDenial ScalarAccessVirtualWrite
  ScalarAccessAlignedVirtualLoad ScalarAccessSourceGeometry
  ScalarAccessBoardExactPmaClintTranslatedAlignedStoreFaultBridge
  ScalarAccessOrdinaryTrapHandler ClockBridge PCBridge
  ScalarAccessBoardExactPmaAddresses ScalarAccessDataPmaAccess ScalarAccessTranslatedAlignment.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_aligned_store_pma_denied_from_walk
    va pa w (source : word64) h pre tlb' walk sys :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  is_aligned va w = true ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  pma_check_range cfg pa (width_bytes_Z w) AccStore false false = None ->
  R_hart h pre ->
  R_scalar_direct_translation_cache tlb pre ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 pre ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists translated ttrans trace,
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans = walk /\
    R_hart (set_tlb h tlb') translated /\
    R_scalar_direct_translation_cache tlb' translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r pre) /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w) (scalar_store_payload w source)
        (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)))
      (translated, mem) trace /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w source)
      walk (StoreFault ExcStoreAccessFault va [] tlb') /\
    bus_txns_step bus walk sys sys /\
    board_mmio_trace board walk = [].
Proof.
  intros cs priv tlb eff mem ai ctx Hva Hactive Htranslation Hram Hsingle
    Hdeny Hhart Hcache Hpaging Hsatp Hcontrols Hlegal.
  destruct Hcontrols as [Hpma Hhtif Hukte Hsse Hpbmt].
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by (split; [reflexivity | apply Z.le_refl]).
  pose proof (scalar_paging_registers_from_hart h pre eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h pre (sys_rom sys)
    (sys_ram sys) AccStore va walk pa tlb' Hhart Hcache Hprofile Sv39PermStore
    (fun _ => Hukte) Hsse Hpbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va pre (sys_ram sys)
      (scalar_exact_board_pte_pma_regions 0x80000000 0 pre Hsize Hpma)
      (R_hart_pmp _ _ Hhart) Hlegal Hhtif)
    Htranslation Hram)
    as (translated & ttrans & Htranslate & Hptw & Htranslated & Hdata_cache & Hframe).
  assert (Htranslated_pma : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Hframe by discriminate. exact Hpma. }
  destruct (sail_scalar_is_vmem_active_board board mem cs eff pre Hprofile) as (tpage & Hpage).
  rewrite Hactive in Hpage.
  pose proof (scalar_paging_registers_from_hart (set_tlb h tlb') translated eff
    Htranslated Hpaging Hsatp) as Hprofile_translated.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff translated Hprofile_translated)
    as (tfault & Hfault_page).
  assert (Hgva : Sail.access_is_gva ai = false).
  { unfold ai, Sail.access_is_gva. destruct eff; reflexivity. }
  assert (Hwidth : 0 < width_bytes_Z w <= 8).
  { destruct w; split; first [reflexivity | apply Z.lt_le_incl; reflexivity]. }
  destruct (scalar_exact_board_translated_store_fragment_pma_denied
    0x80000000 cs priv tlb tlb' pre translated (sys_rom sys) (sys_ram sys) va pa
    (width_bytes_Z w) ai (scalar_store_payload w source) walk ttrans tfault Hsize Hwidth
    Htranslated_pma eq_refl Hgva (R_hart_pmp _ _ Htranslated) Hlegal Hdeny
    Htranslation Htranslate Hfault_page) as (tfragment & Hfragment).
  destruct (sail_scalar_virtual_ranges_agree va true w) as (first & second & Hsplit & Hshape).
  rewrite (scalar_virtual_ranges_aligned va w true Hva) in Hshape.
  assert (Hnosplit : (true && (second >? 0))%bool = false).
  { rewrite Z.gtb_ltb. destruct (true && (0 <? second))%bool; [discriminate Hshape|reflexivity]. }
  set (current := ST.register_lookup sail_priv_reg pre).
  assert (Hpriv : exists tpriv, sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
    (pre, mem) current (pre, mem) tpriv).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpriv as [tpriv Hpriv].
  destruct (sail_vmem_write_addr_single_fragment handle
    ltac:(intros T e [regs memory]; reflexivity) (ST.Virtaddr va) w ai
    (scalar_store_payload w source) (pre, mem) (translated, mem)
    current true first second tpriv tpage tfragment Hpriv
    ltac:(apply MemComposition.memory_trigger_before_disabled)
    eq_refl Hsplit Hnosplit Hpage Hfragment) as (trace & Hrun & _).
  exists translated, ttrans, trace.
  split; [exact Hptw|]. split; [exact Htranslated|]. split; [exact Hdata_cache|].
  split; [exact Hframe|]. split; [exact Hrun|].
  exact (scalar_exact_board_translated_aligned_store_pma_denied_source va pa w source cs priv
    tlb tlb' walk sys Hva Htranslation Hram Hsingle Hdeny).
Qed.
