(** * A translated singleton load stopped by boot-ROM PMP **)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv FenceEquiv HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge RamChunks MemComposition
  ScalarAccessFaultAddress ScalarAccessVirtualRead ScalarAccessSourceGeometry ScalarAccessOrdinaryTrapHandler
  ScalarAccessTrapHandler BoardMmioTrace ScalarPagingProfilePreservation SatpModePreservation
  Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun ScalarAccessPaging ScalarAccessDirectTranslationCache
  ScalarAccessSourceTranslation ScalarAccessBoardSourceWalk ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTranslatedBootRomLoadPmpRangeFault.

Import ListNotations.
Open Scope Z_scope.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_translated_singleton_rom_load_pmp_fault_from_walk
    h sys s va pa fault w walk tlb' :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let len := width_bytes w in
  let target := scalar_fault_address va pa fault in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len)] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some pma_rom_attrs ->
  sail_physical_byte_range (vb_rom_base board) (vb_rom_size board) pa len = true ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_rom_attrs) = Some fault ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  bus_txns_step bus walk sys sys ->
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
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
      (mem_read_bytes (sys_rom sys) pa prefix_len) /\
    (prefix_len <= len)%nat /\
    R_hart (set_tlb h tlb') translated /\
    R_scalar_direct_translation_cache tlb' translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r s).
Proof.
  intros cs priv tlb eff rom ram mem len target ai Hmis Hactive Hplan Hsource Hpma Hrange
    Hnowrap Hdenied Hram Hroute Hhart Hcache Hpaging Hsatp Hcontrols Hlegal.
  pose proof (scalar_exact_board_sv39_pma 0x80000000 s Hcontrols) as Hregions.
  pose proof (scalar_exact_board_sv39_htif 0x80000000 s Hcontrols) as Hhtif.
  pose proof (scalar_exact_board_sv39_ukte 0x80000000 s Hcontrols) as Huser.
  pose proof (scalar_exact_board_sv39_sse 0x80000000 s Hcontrols) as Hsse.
  pose proof (scalar_exact_board_sv39_pbmte 0x80000000 s Hcontrols) as Hpbmt.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000)
    by (split; [reflexivity | apply Z.le_refl]).
  pose proof (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va s ram
    (scalar_exact_board_pte_pma_regions 0x80000000 0 s Hsize Hregions)
    (R_hart_pmp _ _ Hhart) Hlegal Hhtif) as Hpaired.
  pose proof (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h s rom ram AccLoad
    va walk pa tlb' Hhart Hcache Hprofile Sv39PermLoad (fun _ => Huser) Hsse Hpbmt Hpaired Hsource Hram)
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
  assert (Hlen : (1 <= len <= 8)%nat).
  { unfold len. destruct w; cbn [width_bytes]; lia. }
  destruct (scalar_exact_board_boot_rom_load_fragment_pmp_denied cs priv tlb tlb' s translated sys va pa
    fault len [] ai walk ttrans tfaultpage Hlen Hregions' Hhtif' eq_refl Hgva
    (R_hart_pmp _ _ Htranslated) Hlegal Hpma Hrange Hnowrap Hdenied Hsource Hram Hroute Htranslate Hfaultpage)
    as (reads & prefix_len & tread & Hsource_read & Hbus & Hprojection & Hbytes & Hprefix & Hlow).
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists trace, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) trace).
  { eexists. econstructor; [reflexivity | constructor]. }
  destruct Hpre as [tpre Hpre].
  set (outcome := ST.Trap (ST.register_lookup sail_priv_reg translated,
    scalar_fault_context true false target (Sail.zeros' 5), sail_pc translated)).
  destruct (sail_scalar_virtual_ranges_agree va true w) as (first & second & Hsplit & Hpieces).
  assert (Hsingle : (true && (second >? 0))%bool = false).
  { rewrite Z.gtb_ltb. rewrite Hplan in Hpieces.
    destruct (true && (0 <? second))%bool; [discriminate Hpieces | reflexivity]. }
  pose proof (sail_vmem_read_addr_single_fragment_fault handle
    ltac:(intros T e [regs ram']; reflexivity) (ST.Virtaddr va) w ai
    (s, mem) (translated, mem) current true first second outcome tpre tpage tread Hpre
    ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl Hsplit Hsingle Hpage Hlow)
    as Hvirtual.
  assert (Hload : load_scalar_using translate_addr_direct cfg cs priv [] tlb va w
    (walk ++ reads) (LoadFault ExcLoadAccessFault target tlb')).
  { unfold load_scalar_using. rewrite Hmis.
    change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w)
      (walk ++ reads) (LoadFault ExcLoadAccessFault target tlb')).
    rewrite Hactive, Hplan. exact Hsource_read. }
  exists translated, ttrans, (tpre ++ tpage ++ tread), reads, prefix_len.
  split; [exact Htranslate |].
  split; [exact Hwalk |].
  split; [exact Hvirtual |].
  split; [exact Hload |].
  split; [exact Hbus |].
  split; [exact Hprojection |].
  split; [exact Hbytes |].
  split; [exact Hprefix |].
  split; [exact Htranslated |].
  split; [exact Hcache' | exact Hframe].
Qed.
