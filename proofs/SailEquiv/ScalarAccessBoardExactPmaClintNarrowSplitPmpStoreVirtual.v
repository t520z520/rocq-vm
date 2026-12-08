(** * Bare virtual faults from PMP denial in narrow CLINT stores *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailScalarPhysicalBus SailPhysicalBus HartStateEquiv MachineRegisterEquiv ClintEquiv_Profile
  PCBridge ClockBridge FenceEquiv XRegBridge TryStepSuccess IrqEquivUpdateFull IrqEquivTimerProfile JumpAlignment
  ScalarAccessUpdateMip ScalarAccessDirectTranslationCache ScalarAccessFetchDataFrame ScalarAccessCounterGates ScalarAccessBoardTranslationProfile
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ScalarAccessPointerMask PmpEquiv Sv39EquivPmpScan BoardMmioTrace ScalarAccessBoardCachePostlude
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaLoadBoardFinishLength ScalarAccessBoardExactPmaCompressedLoadReflect
  ScalarAccessActiveBaseInversion MemComposition
  ScalarAccessBoardClintWordLoadRoute ScalarAccessBoardExactPmaClintNarrowStoreFault
  ScalarAccessBoardExactPmaClintNarrowCheckedWrite ScalarAccessSetupPmm ScalarAccessExecuteStore ScalarAccessPaging ScalarAccessBareTranslation
  ScalarAccessVirtualWrite ScalarAccessSourceGeometry ScalarAccessBoardExactPmaBareLoadDenial
  ScalarAccessTrapHandler ScalarAccessPmaRangeComposition
  ScalarAccessOrdinaryTrapHandler BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import ScalarAccessVirtualRead ScalarAccessFaultAddress
  ScalarAccessBoardExactPmaClintSplitWindowSource
  ScalarAccessBoardExactPmaClintNarrowSplitPmpStorePhysical.

Import ListNotations.
From RocqVMProofs.SailEquiv Require Import ActiveOpImm PrivEquiv_MretSretMacro ScalarAccessGeometry.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.


Theorem scalar_exact_board_clint_narrow_split_virtual_store_pmp_fault
    pa w chunk denied (source : word64) cs priv tlb sys s :
  let fault := bv_add_Z pa (Z.of_nat denied * width_bytes_Z chunk) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let width := width_bytes_Z w in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let context := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault in
  scalar_clint_window_narrow_split pa w chunk ->
  (denied < scalar_clint_window_split_count w chunk)%nat ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  scalar_paging_registers cs eff s ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  (forall i, (i < denied)%nat ->
    pmp_check (csr_pmp cs) eff (bv_add_Z pa (Z.of_nat i * width_bytes_Z chunk)) chunk AccStore = true) ->
  pmp_check (csr_pmp cs) eff fault chunk AccStore = false ->
  exists trace,
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr pa) width (scalar_store_payload w source) (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg s, context, sail_pc s)))
      (s, mem) trace /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb pa w (word_to_le_bytes w source)
      [] (StoreFault ExcStoreAccessFault fault [] tlb).
Proof.
  intros fault mem eff width ai context Hscope Hidx Hhart Hprofile Hbare Hregions Hpmp Hlegal Hbefore Hafter.
  destruct (scalar_exact_board_clint_narrow_split_store_pmp_fault pa w chunk denied source cs priv tlb sys s
    Hscope Hidx Hhart Hbare Hregions Hpmp Hlegal Hbefore Hafter) as (tea & Hea & Hsource).
  destruct (sail_scalar_translate_bare board cs eff pa (ST.Store ST.Data) s mem
    Hprofile Hbare eq_refl) as (ttrans & Htrans).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hprofile) as (tpage & Hpage).
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) (translation_active cs eff) (s, mem) tpage) in Hpage.
  rewrite Hbare in Hpage.
  destruct (sail_bare_load_fragment_fault_address board s mem ai pa fault tpage Hpage)
    as (taddr & Haddr).
  set (current := ST.register_lookup sail_priv_reg s).
  set (outcome := ST.Trap (current, context, sail_pc s)).
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  assert (Hcontext : Sail.mem_exception_context (ST.E_SAMO_Access_Fault tt) fault ai = context)
    by exact (scalar_fault_mem_context false false fault ai Hgva).
  assert (Herror : exists ttrap, sail_run handle
    (Sail.memory_exception (ST.E_SAMO_Access_Fault tt) fault ai) (s, mem) outcome (s, mem) ttrap).
  { unfold Sail.memory_exception, Sail.trap, outcome, current, sail_priv_reg, sail_pc.
    rewrite Hcontext. eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Herror as (ttrap & Htrap).
  pose proof (sail_translate_and_write_scalar_announce_fault handle pa pa fault width
    (scalar_store_payload w source) ai ST.PBMT_PMA tt (ST.E_SAMO_Access_Fault tt) fault outcome
    (s, mem) (s, mem) (s, mem) (s, mem) (s, mem)
    ttrans tea taddr ttrap Htrans Hea Haddr Htrap) as Hfragment.
  destruct (sail_scalar_virtual_ranges_agree pa false w) as (first & second & Hsplit & _).
  assert (Hpre : exists pre, sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
    (s, mem) current (s, mem) pre).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpre as (pre & Hpre).
  destruct (sail_vmem_write_addr_single_fragment handle
    ltac:(intros T e [regs memory]; reflexivity) (ST.Virtaddr pa) w ai (scalar_store_payload w source)
    (s, mem) (s, mem) current false first second pre tpage (ttrans ++ tea ++ taddr ++ ttrap)
    Hpre ltac:(unfold Sail.match_memory_trigger_before; rewrite SailPostlude.sail_sdtrig_disabled; reflexivity)
    eq_refl Hsplit eq_refl Hpage Hfragment) as (trace & Hvirtual & _).
  exists trace. exact (conj Hvirtual Hsource).
Qed.

