(** * A translated split load stopped by PMP in its first RAM or ROM range *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv FenceEquiv HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge RamChunks MemComposition
  ScalarAccessFaultAddress ScalarAccessOrdinaryTrapHandler ScalarAccessTrapHandler BoardMmioTrace
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun ScalarAccessPaging ScalarAccessDirectTranslationCache
  ScalarAccessSourceTranslation ScalarAccessBoardSourceWalk ScalarAccessBoardExactPmaTranslation
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighPmpFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedBootRomLoadPmpRangeFault
  ScalarAccessBoardExactPmaTranslatedRamLoadPmpRangeFault
  ScalarAccessBoardExactPmaBootRomReadPermissions
  ScalarAccessBoardExactPmaTwoSuccessfulWalks.

Import ListNotations.
Open Scope Z_scope.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_translated_memory_first_range_pmp_fault_from_walk
    from_rom h sys s va pa fault w len second walk tlb' :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let target := scalar_fault_address va pa fault in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  scalar_exact_board_memory_range_pmp_denied from_rom cs eff pa len fault ->
  scalar_source_single_hart sys ->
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
  exists translated ttrans trace reads prefix_len,
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
      (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans = walk /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated,
        scalar_fault_context true false target (Sail.zeros' 5), sail_pc translated)))
      (translated, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w
      (walk ++ reads) (LoadFault ExcLoadAccessFault target tlb') /\
    bus_txns_step bus (walk ++ reads) sys sys /\
    board_mmio_trace board (walk ++ reads) = [] /\
    flat_map data_read_bytes reads = addressed_bytes pa
      (mem_read_bytes (scalar_exact_board_read_image from_rom sys) pa prefix_len) /\
    (prefix_len <= len)%nat /\
    R_hart (set_tlb h tlb') translated /\
    R_scalar_direct_translation_cache tlb' translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r s).
Proof.
  intros cs priv tlb eff rom ram mem target ai Hmis Hactive Hplan Hsource Hprotection
    Hsingle Hram Hroute Hhart Hcache Hpaging Hsatp Hregions Hhtif Huser Hsse Hpbmt Hlegal.
  destruct (scalar_exact_board_translated_read_range_sizes va w len second Hplan) as [Hlen _].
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
  assert (Hhtif' : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None).
  { now rewrite Hframe by discriminate. }
  pose proof (scalar_paging_registers_from_hart (set_tlb h tlb') translated eff
    Htranslated Hpaging Hsatp) as Hprofile'.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hprofile) as (tpage & Hpage).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff translated Hprofile') as (tfaultpage & Hfaultpage).
  rewrite Hactive in Hpage, Hfaultpage.
  assert (Hgva : Sail.access_is_gva ai = false).
  { unfold ai, Sail.access_is_gva. destruct eff; reflexivity. }
  assert (Hread : exists reads prefix_len tread,
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, len); second]
      (walk ++ reads) (LoadFault ExcLoadAccessFault target tlb') /\
    bus_txns_step bus (walk ++ reads) sys sys /\
    board_mmio_trace board (walk ++ reads) = [] /\
    flat_map data_read_bytes reads = addressed_bytes pa
      (mem_read_bytes (scalar_exact_board_read_image from_rom sys) pa prefix_len) /\
    (prefix_len <= len)%nat /\
    sail_run handle
      (Sail.translate_and_read_value (ST.Virtaddr va) (Z.of_nat len) (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated,
        scalar_fault_context true false target (Sail.zeros' 5), sail_pc translated))) (translated, mem) tread).
  { unfold scalar_exact_board_memory_range_pmp_denied in Hprotection.
    destruct from_rom; destruct Hprotection as [Hrange Hdenied].
    - destruct (scalar_exact_board_boot_rom_read_permissions pa len Hrange) as (Hpma & _ & Hnowrap).
      exact (scalar_exact_board_boot_rom_load_fragment_pmp_denied cs priv tlb tlb'
        s translated sys va pa fault len [second] ai walk ttrans tfaultpage
        Hlen Hregions' Hhtif' eq_refl Hgva (R_hart_pmp _ _ Htranslated) Hlegal
        Hpma Hrange Hnowrap Hdenied Hsource Hram Hroute Htranslate Hfaultpage).
    - exact (scalar_exact_board_ram_load_fragment_pmp_denied cs priv tlb tlb'
        s translated sys va pa fault len [second] ai walk ttrans tfaultpage
        Hlen Hregions' Hhtif' eq_refl Hgva (R_hart_pmp _ _ Htranslated) Hlegal
        Hrange Hdenied Hsource Hram Hsingle Htranslate Hfaultpage). }
  destruct Hread as (reads & prefix_len & tread & Hsource_read & Hbus & Hprojection & Hbytes & Hprefix & Hlow).
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists trace, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) trace).
  { eexists. econstructor; [reflexivity | constructor]. }
  destruct Hpre as [tpre Hpre].
  set (outcome := ST.Trap (ST.register_lookup sail_priv_reg translated,
    scalar_fault_context true false target (Sail.zeros' 5), sail_pc translated)).
  pose proof (sail_clint_translated_first_range_read_fault handle
    ltac:(intros T e [regs ram']; reflexivity) va w len second ai
    (s, mem) (translated, mem) current outcome tpre tpage tread Hplan Hpre
    ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl Hpage Hlow) as Hvirtual.
  assert (Hload : load_scalar_using translate_addr_direct cfg cs priv [] tlb va w
    (walk ++ reads) (LoadFault ExcLoadAccessFault target tlb')).
  { unfold load_scalar_using. rewrite Hmis.
    change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w)
      (walk ++ reads) (LoadFault ExcLoadAccessFault target tlb')).
    rewrite Hactive, Hplan. exact Hsource_read. }
  exists translated, ttrans, (tpre ++ tpage ++ tread), reads, prefix_len.
  exact (conj Htranslate (conj Hwalk (conj Hvirtual (conj Hload
    (conj Hbus (conj Hprojection (conj Hbytes (conj Hprefix
      (conj Htranslated (conj Hcache' Hframe)))))))))).
Qed.
