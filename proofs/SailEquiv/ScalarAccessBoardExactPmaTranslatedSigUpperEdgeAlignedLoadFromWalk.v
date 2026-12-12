(** * Aligned scalar loads at the exact upper SIG edge from an actual walk *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv FenceEquiv HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge RamChunks MemComposition
  ScalarAccessFaultAddress ScalarAccessVirtualRead ScalarAccessSourceGeometry ScalarAccessOrdinaryTrapHandler ScalarAccessTrapHandler BoardMmioTrace
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun ScalarAccessPaging ScalarAccessDirectTranslationCache
  ScalarAccessSourceTranslation ScalarAccessBoardSourceWalk ScalarAccessBoardExactPmaTranslation
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessBoardExactPmaLoadFragmentDenial
  ScalarAccessBoardExactPmaTwoSuccessfulWalks
  ScalarAccessBoardExactPmaTranslatedSigUpperEdgeAlignedLoadSource ScalarAccessAlignedVirtualLoad.

Import ListNotations.
Open Scope Z_scope.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition sig_upper_edge : paddr := Z_to_bv 64 0x0C000020.

(** A translated, aligned scalar load of any supported width reaches the
    exact first byte beyond SIG, where PMA returns an access fault. *)
Theorem scalar_exact_board_translated_sig_upper_edge_aligned_load_fault_from_walk
    h sys s va walk tlb' w :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let pa := sig_upper_edge in
  let width := width_bytes_Z w in
  translation_active cs eff = true ->
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  bus_txns_step bus walk sys sys ->
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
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
  exists translated ttrans trace,
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
      (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans = walk /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated,
        scalar_fault_context true false va (Sail.zeros' 5), sail_pc translated)))
      (translated, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w walk
      (LoadFault ExcLoadAccessFault va tlb') /\
    bus_txns_step bus walk sys sys /\
    board_mmio_trace board walk = [] /\
    R_hart (set_tlb h tlb') translated /\
    R_scalar_direct_translation_cache tlb' translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r s).
Proof.
  intros cs priv tlb eff rom ram mem ai pa width Hactive Halign Hsource
    Hram Hroute Hhart Hcache Hpaging Hsatp Hregions Hhtif Huser Hsse Hpbmt Hlegal.
  assert (Hplan : scalar_virtual_ranges true va w = [(va, width_bytes w)]).
  { apply scalar_virtual_ranges_aligned. exact Halign. }
  assert (Hpma : pma_check_range cfg pa width AccLoad false false = None).
  { destruct w; vm_compute; reflexivity. }
  pose proof (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) as Hprofile.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000)
    by (split; [reflexivity | apply Z.le_refl]).
  pose proof (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va s ram
    (scalar_exact_board_pte_pma_regions 0x80000000 0 s Hsize Hregions)
    (R_hart_pmp _ _ Hhart) Hlegal Hhtif) as Hpaired.
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h s rom ram AccLoad
    va walk pa tlb' Hhart Hcache Hprofile Sv39PermLoad
    Huser Hsse Hpbmt Hpaired Hsource Hram)
    as (translated & ttrans & Htranslate & Hwalk & Htranslated & Hcache' & Hframe).
  assert (Hregions' : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000).
  { now rewrite Hframe by discriminate. }
  pose proof (scalar_paging_registers_from_hart (set_tlb h tlb') translated eff
    Htranslated Hpaging Hsatp) as Hprofile'.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hprofile) as (tpage & Hpage).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff translated Hprofile') as (tfaultpage & Hfaultpage).
  rewrite Hactive in Hpage, Hfaultpage.
  assert (Hgva : Sail.access_is_gva ai = false).
  { unfold ai, Sail.access_is_gva. destruct eff; reflexivity. }
  assert (Hwidth : 0 < width <= 8) by (unfold width; destruct w; cbv [width_bytes_Z width_bytes]; lia).
  destruct (scalar_exact_board_load_fragment_pma_denied 0x80000000 cs priv tlb tlb'
    s translated rom ram va pa (width_bytes w) [] ai walk ttrans tfaultpage
    Hsize Hwidth Hregions' eq_refl Hgva (R_hart_pmp _ _ Htranslated) Hlegal
    Hpma Hsource Htranslate Hfaultpage) as (tread & _ & _ & Hlow).
  pose proof (scalar_exact_board_data_walk_projects_no_mmio cs priv tlb tlb'
    va pa AccLoad walk ram Hsource Hram) as Hprojection.
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists trace, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) trace).
  { eexists. econstructor; [reflexivity | constructor]. }
  destruct Hpre as [tpre Hpre].
  set (outcome := ST.Trap (ST.register_lookup sail_priv_reg translated,
    scalar_fault_context true false va (Sail.zeros' 5), sail_pc translated)).
  destruct (sail_scalar_virtual_ranges_agree va true w) as (first & second & Hsplit & Hpieces).
  assert (Hsingle : (true && (second >? 0))%bool = false).
  { rewrite Z.gtb_ltb. rewrite Hplan in Hpieces.
    destruct (true && (0 <? second))%bool; [discriminate Hpieces | reflexivity]. }
  pose proof (sail_vmem_read_addr_single_fragment_fault handle
    ltac:(intros T e [regs ram']; reflexivity) (ST.Virtaddr va) w ai
    (s, mem) (translated, mem) current true first second outcome tpre tpage tread Hpre
    ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl
    Hsplit Hsingle Hpage Hlow) as Hvirtual.
  assert (Hload : load_scalar_using translate_addr_direct cfg cs priv [] tlb va w walk
    (LoadFault ExcLoadAccessFault va tlb')).
  { exact (scalar_exact_board_translated_sig_upper_edge_aligned_load_fault_source
      h va walk tlb' w Hsource Halign). }
  exists translated, ttrans, (tpre ++ tpage ++ tread).
  exact (conj Htranslate (conj Hwalk (conj Hvirtual (conj Hload
    (conj Hroute (conj Hprojection (conj Htranslated (conj Hcache' Hframe)))))))).
Qed.
