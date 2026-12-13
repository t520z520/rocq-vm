(** * An aligned SIG version load denied by PMP after a successful translation *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv MemComposition
  SailPhysicalBus SailScalarPhysicalBus Sv39EquivPmpScan ScalarAccessSourceGeometry
  ScalarAccessVirtualRead ScalarAccessAlignedVirtualLoad ScalarAccessOrdinaryTrapHandler
  ClockBridge PCBridge BoardMmioTrace ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadSource
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadPmpFault
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_translated_aligned_sig_load_pmp_fault
    va cs priv tlb tlb' walk sys s translated ai tpage ttrans tfaultpage :
  let pa := scalar_sig_version_load_pa in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let eff := effective_priv cs priv AccLoad in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg translated,
    scalar_address_exception_context (ST.E_Load_Access_Fault tt) va, sail_pc translated) in
  is_aligned va W4 = true ->
  pmp_check (csr_pmp cs) eff pa W4 AccLoad = false ->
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
      (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z W4) (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (translated, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va W4 walk
      (LoadFault ExcLoadAccessFault va tlb') /\
    board_mmio_trace board walk = [].
Proof.
  intros pa ram mem eff outcome Halign Hdeny Hpriv Hgva Hsource Hram Hroute
    Htranslate Hpage Hfaultpage Hregions Hpmp Hlegal.
  destruct (scalar_exact_board_sig_version_load_fragment_pmp_fault
    cs priv tlb tlb' s translated sys va ai walk ttrans tfaultpage
    Hdeny Hregions Hpriv Hgva Hpmp Hlegal Hsource Hram Htranslate Hfaultpage)
    as (tread & _ & Hmmio & Hread).
  destruct (sail_scalar_virtual_ranges_agree va true W4) as (first & second & Hsplit & Hplan).
  assert (Hsingle : (true && (second >? 0))%bool = false).
  { rewrite Z.gtb_ltb. rewrite (scalar_virtual_ranges_aligned va W4 true Halign) in Hplan.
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
      ltac:(intros T e [regs ram']; reflexivity) (ST.Virtaddr va) W4 ai (s, mem)
      (translated, mem) current true first second outcome tpre tpage tread Hpre
      ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl
      Hsplit Hsingle Hpage Hread).
  - split; [|exact Hmmio].
    pose proof (scalar_exact_board_translated_aligned_sig_load_source va cs priv tlb tlb'
      walk sys sys Halign Hsource Hroute) as Hread_source.
    cbv beta iota zeta in Hread_source.
    unfold pa, eff in Hdeny. rewrite Hdeny, app_nil_r in Hread_source.
    exact (proj1 Hread_source).
Qed.
