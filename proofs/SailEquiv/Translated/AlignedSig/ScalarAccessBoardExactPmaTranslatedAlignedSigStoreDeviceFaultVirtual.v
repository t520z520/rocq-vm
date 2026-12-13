(** * Generated aligned SIG stores reject unsupported register and width pairs at the original VA *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan MemComposition
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses ScalarAccessExecuteStore
  ScalarAccessDataPmaAccess ScalarAccessFaultAddress ScalarAccessOrdinaryTrapHandler
  ScalarAccessAlignedStorePmpRun ScalarAccessVirtualWrite ScalarAccessSourceGeometry
  ScalarAccessAlignedVirtualLoad ClockBridge PCBridge
  ScalarAccessAlignedSource ScalarAccessBoardExactPmaSigStoreDecode
  ScalarAccessBoardExactPmaCheckedMmioStoreFaultAt
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultSource
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultMmio
  ScalarAccessBoardExactPmaClintTranslatedStoreValueFaultFragment.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem sail_sig_translated_aligned_store_device_fault
    va pa w (source : word64) cs priv sys pre translated ai ttrans tpage tfault :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  is_aligned va w = true ->
  is_aligned pa w = true ->
  range_contains sail_sig_base sail_sig_size pa w = true ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  scalar_sig_native_store_target pa w = ScalarSigRejected ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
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
  intros mem eff ctx Halign Hpa Hrange Hallow Hreject Hpriv Hgva Hid Hregions Hpmp Hlegal
    Htranslate Hpage Hfault_page.
  destruct (scalar_exact_board_translated_aligned_sig_store_rejected_mmio pa w
    (scalar_store_payload w source) sys translated Hrange Hreject Hid)
    as (tmmio & tdevice & Hmmio & Hdevice).
  destruct (scalar_exact_board_checked_mmio_store_fault_at pa w source cs priv sys translated
    (scalar_exact_board_sig_store_aperture_pma pa w Hrange)
    (ScalarAccessAlignedSource.scalar_aligned_remainder pa w Hpa)
    (ex_intro _ tmmio Hmmio) Hregions Hpmp Hlegal Hallow (ex_intro _ tdevice Hdevice)) as (tea & twrite & Hea & Hwrite).
  fold mem eff in Hea, Hwrite. rewrite <- Hpriv in Hea, Hwrite.
  pose proof (sail_scalar_fault_address_paged handle ai va pa pa (translated, mem) tfault Hfault_page) as Haddr.
  assert (Hfaultaddr : scalar_fault_address va pa pa = va).
  { unfold scalar_fault_address. now rewrite Z.sub_diag, bv_add_Z_0. }
  rewrite Hfaultaddr in Haddr.
  destruct (sail_clint_translated_store_value_fault_fragment board va pa pa va (width_bytes_Z w)
    (scalar_store_payload w source) ai pre translated translated mem mem ttrans tea twrite tfault
    Hgva Htranslate Hea Hwrite Haddr) as (tfrag & Hfrag).
  destruct (sail_scalar_virtual_ranges_agree va true w) as (first & second & Hsplit & Hplan).
  assert (Hsingle : (true && (second >? 0))%bool = false).
  { rewrite Z.gtb_ltb. rewrite (scalar_virtual_ranges_aligned va w true Halign) in Hplan.
    destruct (true && (0 <? second))%bool; [discriminate Hplan | reflexivity]. }
  assert (Hread : exists trace,
    sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
      (pre, mem) (ST.register_lookup sail_priv_reg pre) (pre, mem) trace).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hread as (tread & Hread).
  destruct (sail_vmem_write_addr_single_fragment handle
    ltac:(intros T e [regs ram]; reflexivity) (ST.Virtaddr va) w ai (scalar_store_payload w source)
    (pre, mem) (translated, mem) (ST.register_lookup sail_priv_reg pre) true first second tread tpage tfrag
    Hread ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl Hsplit Hsingle Hpage Hfrag)
    as (tr & Hrun & _).
  now exists tr.
Qed.
