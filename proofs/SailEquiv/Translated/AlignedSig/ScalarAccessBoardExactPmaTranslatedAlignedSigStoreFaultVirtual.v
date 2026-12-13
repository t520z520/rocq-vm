(** * Generated aligned signature-version stores reflect PMP or device rejection *)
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
  ScalarAccessAlignedVirtualLoad ClockBridge PCBridge
  ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaTranslatedHighSigStoreRejectedChecked.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition pa := scalar_board_sig_version_write_pa_focused.

Theorem sail_sig_translated_aligned_store_version_fault
    va w (source : word64) cs priv sys pre translated ai ttrans tpage tfault :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  is_aligned va w = true ->
  (pmp_check (csr_pmp cs) eff pa w AccStore = false \/ w <> W4) ->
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
  intros mem eff ctx Halign Hfault Hpriv Hgva Hid Hregions Hpmp Hlegal Htranslate Hpage Hfault_page.
  change (pmp_check (csr_pmp cs) eff pa w AccStore = false \/ w <> W4) in Hfault.
  destruct (pmp_check (csr_pmp cs) eff pa w AccStore) eqn:Hallow.
  - assert (Hreject : w <> W4).
    { destruct Hfault as [Hdenied | Hwidth]; [discriminate Hdenied | exact Hwidth]. }
    destruct (sail_sig_translated_store_version_rejected va w source ai cs priv sys pre translated
      ttrans tfault Hreject Hallow Hpriv Hgva Hid Hregions Hpmp Hlegal Htranslate Hfault_page)
      as (twrite & Hwrite).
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
      (pre, mem) (translated, mem) (ST.register_lookup sail_priv_reg pre) true first second tread tpage twrite
      Hread ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl Hsplit Hsingle Hpage Hwrite)
      as (tr & Hrun & _).
    now exists tr.
  - assert (Halign_pa : is_aligned pa w = true) by (destruct w; reflexivity).
    assert (Hpma : pma_check_range cfg pa (width_bytes_Z w) AccStore false false = Some pma_mmio_attrs)
      by (destruct w; reflexivity).
    assert (Hallow_pma : scalar_data_pma_allows translated true pa (width_bytes_Z w)).
    { destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 translated true pa
        (width_bytes_Z w) ltac:(split; [reflexivity | apply Z.le_refl]) Hregions
        ltac:(destruct w; split; first [reflexivity | apply Z.lt_le_incl; reflexivity]))
        as (tpma & Hrun).
      exists tpma.
      change (pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
        pa (width_bytes_Z w) AccStore false false = Some pma_mmio_attrs) in Hpma.
      cbv beta iota zeta in Hrun. now rewrite Hpma in Hrun. }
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
