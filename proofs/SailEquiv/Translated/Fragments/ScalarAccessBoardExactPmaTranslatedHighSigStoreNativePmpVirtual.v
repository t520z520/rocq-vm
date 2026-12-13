(** * Paged native byte and halfword writes denied by PMP at the SIG version register *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import SailInterruptGenerator Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintNarrowWindowPhysical
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder ScalarAccessBoardExactPmaClintAlignedRejectedStoreSource.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed ScalarAccessPmaRangeComposition
  ScalarAccessGeometry ScalarAccessExecuteStore ScalarAccessBoardClintCheckedRead
  ScalarAccessBoardExactPmaClintNarrowWindowSource.

From RocqVMProofs.SailEquiv Require Import HartStateEquiv PmpEquiv ScalarAccessPmpScan
  Sv39EquivPmpScan ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaClintNarrowCheckedRead ScalarAccessBoardExactPmaClintNarrowCheckedWrite
  ScalarAccessMmioStoreWidth ScalarAccessWriteAnnounce MemComposition.

From RocqVMProofs.SailEquiv Require Import SigEquiv ScalarAccessBoardSigStoreRouteFocused
  BoardMmioTrace ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessTranslateWrite ScalarAccessVirtualWrite ScalarAccessWriteBytes RamChunks
  ScalarAccessAlignedStorePmpRun ScalarAccessFaultAddress ScalarAccessTrapHandler
  ScalarAccessOrdinaryTrapHandler ClockBridge PCBridge ScalarAccessPmpRangeFault ScalarAccessDataPmaAccess
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondStore
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStore
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondStoreFragment
  ScalarAccessBoardExactPmaClintTranslatedWordStoreFaultFragment.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Local Definition pa : paddr := scalar_board_sig_version_write_pa_focused.

Theorem sail_sig_translated_native_store_pmp_denied
    va w (data : mword (8 * width_bytes_Z w)) cs priv sys pre translated ai ttrans tpage :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let allowed := pmp_check (csr_pmp cs) eff pa w AccStore in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  (w = W1 \/ w = W2) ->
  allowed = false ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tpage ->
  exists trace,
    sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) (width_bytes_Z w)
      data
      (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)))
      (translated, mem) trace.
Proof.
  intros mem eff allowed ctx Hwidth Hallow Hpriv Hgva Hregions Hpmp Hlegal Htranslate Hpage.
  pose proof (sail_scalar_fault_address_paged handle ai va pa pa (translated, mem) tpage Hpage) as Haddr.
  assert (Hfaultaddr : scalar_fault_address va pa pa = va).
  { unfold scalar_fault_address. now rewrite Z.sub_diag, bv_add_Z_0. }
  rewrite Hfaultaddr in Haddr.
  assert (Halign : is_aligned pa w = true) by (destruct Hwidth as [-> | ->]; reflexivity).
  assert (Hpma : pma_check_range cfg pa (width_bytes_Z w) AccStore false false = Some pma_mmio_attrs)
    by (destruct Hwidth as [-> | ->]; vm_compute; reflexivity).
  assert (Hpma_run : scalar_data_pma_allows translated true pa (width_bytes_Z w)).
  { destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 translated true pa (width_bytes_Z w)
      ltac:(split; [reflexivity | apply Z.le_refl]) Hregions ltac:(destruct Hwidth as [-> | ->]; split; first [reflexivity | apply Z.lt_le_incl; reflexivity])) as (tpma & Hrun).
    exists tpma.
    change (pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
      pa (width_bytes_Z w) AccStore false false = Some pma_mmio_attrs) in Hpma.
    cbv beta iota zeta in Hrun. now rewrite Hpma in Hrun. }
  destruct (sail_aligned_store_pmp_denied_from_board board (sys_rom sys) (sys_ram sys)
    cs translated eff pa w Halign Hpma_run Hpmp Hlegal Hallow) as (tea & Hea).
  fold mem in Hea. rewrite <- Hpriv in Hea.
  assert (Hcontext : Sail.mem_exception_context (ST.E_SAMO_Access_Fault tt) va ai = ctx)
    by exact (scalar_fault_mem_context false false va ai Hgva).
  assert (Htrap : exists ttrap, sail_run handle
    (Sail.memory_exception (ST.E_SAMO_Access_Fault tt) va ai)
    (translated, mem) (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated))
    (translated, mem) ttrap).
  { unfold Sail.memory_exception, Sail.trap, sail_priv_reg, sail_pc.
    rewrite Hcontext. eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Htrap as [ttrap Htrap].
  exists (ttrans ++ tea ++ tpage ++ ttrap).
  exact (sail_translate_and_write_scalar_announce_fault handle va pa pa (width_bytes_Z w)
    data ai ST.PBMT_PMA tt (ST.E_SAMO_Access_Fault tt) va _
    (pre, mem) (translated, mem) (translated, mem) (translated, mem) (translated, mem)
    ttrans tea tpage ttrap Htranslate Hea Haddr Htrap).
Qed.
