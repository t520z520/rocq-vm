(** * An aligned SIG aperture load denied before a device request after a successful translation *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessDataPmaAccess SailBridge SailRun HartStateEquiv PmpEquiv MemComposition
  SailPhysicalBus SailScalarPhysicalBus Sv39EquivPmpScan ScalarAccessSourceGeometry
  ScalarAccessFaultAddress ScalarAccessTrapHandler ScalarAccessVirtualRead ScalarAccessAlignedVirtualLoad ScalarAccessOrdinaryTrapHandler
  ClockBridge PCBridge BoardMmioTrace ScalarAccessBoardExactPma
  ScalarAccessAlignedSource ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStore
  ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultSource
  ScalarAccessSailPma ScalarAccessAlignedLoadPmpRun ScalarAccessBoardExactPmaAddresses
  ScalarAccessAlignedPmpDenial.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_translated_aligned_sig_aperture_load_pmp_fault
    va pa w cs priv tlb tlb' walk sys s translated ai tpage ttrans tfaultpage :
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let eff := effective_priv cs priv AccLoad in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg translated,
    scalar_address_exception_context (ST.E_Load_Access_Fault tt) va, sail_pc translated) in
  is_aligned va w = true ->
  range_contains sail_sig_base sail_sig_size pa w = true ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = false ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  bus_txns_step (bus_route_step board (MasterHart 0)) walk sys sys ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) (s, mem) true (s, mem) tpage ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tfaultpage ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists trace,
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (translated, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w walk
      (LoadFault ExcLoadAccessFault va tlb') /\
    board_mmio_trace board walk = [].
Proof.
  intros ram mem eff outcome Halign Hrange Hdeny Hpriv Hgva Hsource Hram Hroute
    Htranslate Hpage Hfaultpage Hregions Hpmp Hlegal.
  pose proof (scalar_exact_board_translated_alignment_eq cs priv AccLoad tlb va walk pa tlb'
    w Hsource) as Halign_eq.
  assert (Hpa : is_aligned pa w = true) by congruence.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by (split; [reflexivity | apply Z.le_refl]).
  assert (Hwidth : 0 < width_bytes_Z w <= 8).
  { destruct w; cbv [width_bytes_Z width_bytes]; lia. }
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 translated false pa
    (width_bytes_Z w) Hsize Hregions Hwidth) as (tpma & Hsail).
  pose proof (scalar_exact_board_sig_load_aperture_pma pa w Hrange) as Hpma.
  unfold ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultSource.cfg,
    ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultSource.board in Hpma.
  unfold pma_check_access in Hpma. cbv beta iota zeta in Hsail. rewrite Hpma in Hsail.
  assert (Hallow_sail : scalar_data_pma_allows translated false pa (width_bytes_Z w))
    by (now exists tpma).
  destruct (sail_aligned_load_pmp_denied_from_board board (sys_rom sys) (sys_ram sys)
    cs translated eff pa w Hpa Hallow_sail Hpmp Hlegal Hdeny) as (tphysical & Hphysical).
  cbv zeta in Hphysical. fold eff mem in Hphysical.
  rewrite <- Hpriv in Htranslate, Hphysical.
  pose proof (sail_scalar_fault_address_paged handle ai va pa pa
    (translated, mem) tfaultpage Hfaultpage) as Haddress.
  assert (Hsame : scalar_fault_address va pa pa = va).
  { unfold scalar_fault_address. rewrite Z.sub_diag. apply bv_add_Z_0. }
  rewrite Hsame in Haddress.
  assert (Hcontext : Sail.mem_exception_context (ST.E_Load_Access_Fault tt) va ai =
    scalar_address_exception_context (ST.E_Load_Access_Fault tt) va).
  { exact (scalar_fault_mem_context true false va ai Hgva). }
  assert (Herror : exists ttrap, sail_run handle
    (Sail.memory_exception (ST.E_Load_Access_Fault tt) va ai)
    (translated, mem) outcome (translated, mem) ttrap).
  { unfold Sail.memory_exception, Sail.trap, outcome, sail_priv_reg, sail_pc.
    rewrite Hcontext. eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Herror as (ttrap & Htrap).
  set (tread := ttrans ++ tphysical ++ tfaultpage ++ ttrap).
  pose proof (sail_translate_and_read_scalar_physical_fault handle va pa pa (width_bytes_Z w) ai
    ST.PBMT_PMA tt (ST.E_Load_Access_Fault tt) va outcome (s, mem) (translated, mem)
    (translated, mem) (translated, mem) (translated, mem)
    ttrans tphysical tfaultpage ttrap Htranslate Hphysical Haddress Htrap) as Hread.
  destruct (sail_scalar_virtual_ranges_agree va true w) as (first & second & Hsplit & Hplan).
  assert (Hsingle : (true && (second >? 0))%bool = false).
  { rewrite Z.gtb_ltb. rewrite (scalar_virtual_ranges_aligned va w true Halign) in Hplan.
    destruct (true && (0 <? second))%bool; [discriminate Hplan | reflexivity]. }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists trace,
    sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) trace).
  { eexists. econstructor; [reflexivity | constructor]. }
  destruct Hpre as [tpre Hpre].
  exists (tpre ++ tpage ++ tread).
  split.
  - exact (sail_vmem_read_addr_single_fragment_fault handle
      ltac:(intros T e [regs ram']; reflexivity) (ST.Virtaddr va) w ai (s, mem)
      (translated, mem) current true first second outcome tpre tpage tread Hpre
      ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl
      Hsplit Hsingle Hpage Hread).
  - split.
    + exact (scalar_aligned_load_pmp_denied_source translate_addr_direct cfg cs priv [] tlb tlb'
        va pa w walk Halign Hsource Hdeny).
    + exact (scalar_exact_board_data_walk_projects_no_mmio cs priv tlb tlb'
        va pa AccLoad walk ram Hsource Hram).
Qed.
