(** * Generated aligned SIG platform stores reject reserved payload bits at the original VA *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan MemComposition
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses ScalarAccessExecuteStore
  ScalarAccessDataPmaAccess ScalarAccessFaultAddress ScalarAccessOrdinaryTrapHandler
  ScalarAccessAlignedStorePmpRun ScalarAccessVirtualWrite ScalarAccessSourceGeometry
  ScalarAccessAlignedVirtualLoad ClockBridge PCBridge
  ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaCheckedMmioStoreFaultAt
  ScalarAccessBoardExactPmaSigPlatformStoreRejected ScalarAccessPmaRangeComposition
  ScalarAccessBoardExactPmaClintTranslatedStoreValueFaultFragment.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition pa := scalar_board_sig_platform_write_pa_focused.

Theorem sail_sig_translated_aligned_platform_store_reserved
    va (source : word64) cs priv sys pre translated ai ttrans tpage tfault :
  let w := W4 in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  is_aligned va w = true ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  sail_sig_platform_write (sys_sig sys) (zext64 (scalar_store_payload W4 source)) = None ->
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
  intros w mem eff ctx Halign Hallow Hreserved Hpriv Hgva Hid Hregions Hpmp Hlegal Htranslate Hpage Hfault_page.
  assert (Hmmio : exists trace, sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 4)
      (translated, mem) true (translated, mem) trace).
  { eexists. unfold Sail.within_mmio_writable, ST.Defs.or_boolM.
    change (Sail.get_config_rvfi tt) with false.
    eapply sail_run_bind with (v := false).
    - unfold Sail.within_clint.
      change (ST.not Sail.plat_have_clint) with false.
      eapply SailRunNext; [reflexivity|]. cbn beta iota zeta. rewrite Hid. constructor.
    - cbn beta iota zeta.
      change (Sail.within_sig (ST.Physaddr pa) 4) with (ST.returnM true).
      eapply sail_run_bind with (v := true); constructor. }
  destruct (scalar_sig_platform_rejected_word_runs (scalar_store_payload W4 source) (sys_sig sys)
    translated Hreserved) as (tdevice & Hdevice).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hdevice) as Hdevice_physical.
  destruct (scalar_exact_board_checked_mmio_store_fault_at pa W4 source cs priv sys translated
    eq_refl eq_refl Hmmio Hregions Hpmp Hlegal Hallow (ex_intro _ tdevice Hdevice_physical))
    as (tea & twrite & Hea & Hwrite).
  fold pa mem eff in Hea, Hwrite. rewrite <- Hpriv in Hea, Hwrite.
  pose proof (sail_scalar_fault_address_paged handle ai va pa pa (translated, mem) tfault Hfault_page) as Haddr.
  assert (Hfaultaddr : scalar_fault_address va pa pa = va).
  { unfold scalar_fault_address. now rewrite Z.sub_diag, bv_add_Z_0. }
  rewrite Hfaultaddr in Haddr.
  destruct (sail_clint_translated_store_value_fault_fragment board va pa pa va 4
    (scalar_store_payload W4 source) ai pre translated translated mem mem ttrans tea twrite tfault
    Hgva Htranslate Hea Hwrite Haddr) as (tfrag & Hfrag).
  destruct (sail_scalar_virtual_ranges_agree va true W4) as (first & second & Hsplit & Hplan).
  assert (Hsingle : (true && (second >? 0))%bool = false).
  { rewrite Z.gtb_ltb. rewrite (scalar_virtual_ranges_aligned va W4 true Halign) in Hplan.
    destruct (true && (0 <? second))%bool; [discriminate Hplan | reflexivity]. }
  assert (Hread : exists trace,
    sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
      (pre, mem) (ST.register_lookup sail_priv_reg pre) (pre, mem) trace).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hread as (tread & Hread).
  destruct (sail_vmem_write_addr_single_fragment handle
    ltac:(intros T e [regs ram]; reflexivity) (ST.Virtaddr va) W4 ai (scalar_store_payload W4 source)
    (pre, mem) (translated, mem) (ST.register_lookup sail_priv_reg pre) true first second tread tpage tfrag
    Hread ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl Hsplit Hsingle Hpage Hfrag)
    as (tr & Hrun & _).
  now exists tr.
Qed.
