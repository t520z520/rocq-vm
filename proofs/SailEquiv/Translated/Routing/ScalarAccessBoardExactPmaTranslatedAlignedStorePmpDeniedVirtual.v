(** * Generated translated aligned stores reflect a denied PMP check *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan MemComposition
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses ScalarAccessExecuteStore
  ScalarAccessDataPmaAccess ScalarAccessFaultAddress ScalarAccessOrdinaryTrapHandler
  ScalarAccessAlignedStorePmpRun ScalarAccessVirtualWrite ScalarAccessSourceGeometry
  ScalarAccessAlignedVirtualLoad ClockBridge PCBridge.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem sail_exact_board_translated_aligned_store_pmp_denied
    va pa w (source : word64) cs priv sys pre translated ai ttrans tpage tfault :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  is_aligned va w = true ->
  is_aligned pa w = true ->
  scalar_data_pma_allows translated true pa (width_bytes_Z w) ->
  pmp_check (csr_pmp cs) eff pa w AccStore = false ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (pre, mem) true (pre, mem) tpage ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tfault ->
  exists trace,
    sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w)
      (scalar_store_payload w source) (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)))
      (translated, mem) trace.
Proof.
  intros mem eff ctx Halign Halign_pa Hallow_pma Hallow Hpriv Hgva Hpmp Hlegal Htranslate Hpage Hfault_page.
  destruct (sail_aligned_store_pmp_denied_from_board board (sys_rom sys) (sys_ram sys)
    cs translated eff pa w Halign_pa Hallow_pma Hpmp Hlegal Hallow) as (tea & Hea).
  fold mem in Hea. rewrite <- Hpriv in Hea.
  pose proof (sail_scalar_fault_address_paged handle ai va pa pa (translated, mem) tfault Hfault_page)
    as Haddress.
  assert (Hsame : scalar_fault_address va pa pa = va).
  { unfold scalar_fault_address. now rewrite Z.sub_diag, bv_add_Z_0. }
  rewrite Hsame in Haddress.
  exact (sail_vmem_write_aligned_store_pmp_denied board pre translated (sys_rom sys) (sys_ram sys)
    va pa w (scalar_store_payload w source) ai true tpage ttrans tea tfault
    Halign Hgva Hpage Htranslate Hea Haddress).
Qed.
