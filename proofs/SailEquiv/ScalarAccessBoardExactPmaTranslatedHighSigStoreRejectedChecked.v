(** * PMP-permitted narrow generated stores to SIG version return access faults *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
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

From RocqVM.Bus Require Import SailInterruptGenerator.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaTranslatedHighSigStoreRejectedPhysical
  ScalarAccessBoardExactPmaClintTranslatedStoreValueFaultFragment
  ScalarAccessFaultAddress ScalarAccessTrapHandler ScalarAccessOrdinaryTrapHandler ClockBridge PCBridge.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_sig_version_checked_store_rejected w (source : word64) cs priv sys s :
  let pa := scalar_board_sig_version_write_pa_focused in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let width := width_bytes_Z w in
  w <> W4 ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  exists ea_trace write_trace,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) width (pmp_sail_priv eff)
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Ok tt) (s, mem) ea_trace /\
    sail_run handle (Sail.mem_write_value (ST.Physaddr pa) width (scalar_store_payload w source)
      (pmp_sail_priv eff) (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) write_trace.
Proof.
  intros pa mem eff width Hreject Hhart Hregions Hpmp Hlegal Hallow.
  pose proof (sail_sig_version_rejected_store w s (scalar_store_payload w source) Hreject) as Hdevice.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hdevice) as Hwrite.
  assert (Hmmio : exists tmmio, sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) width)
      (s, mem) true (s, mem) tmmio).
  { eexists.
    unfold Sail.within_mmio_writable, ST.Defs.or_boolM.
    change (Sail.get_config_rvfi tt) with false.
    eapply sail_run_bind with (v := false).
    - unfold Sail.within_clint.
      change (ST.not Sail.plat_have_clint) with false.
      eapply SailRunNext; [reflexivity|]. cbn beta iota zeta. rewrite Hhart.
      destruct w; try contradiction; constructor.
    - cbn beta iota zeta.
      assert (Hsig : Sail.within_sig (ST.Physaddr pa) width = ST.returnM true).
      { destruct w; try contradiction; reflexivity. }
      rewrite Hsig.
      eapply sail_run_bind with (v := true); constructor. }
  destruct Hmmio as (tmmio & Hmmio).
  assert (Hrem : Z.rem (bv_unsigned pa) width = 0).
  { destruct w; reflexivity. }
  assert (Hsize : 0 < width <= 8).
  { destruct w; cbv [width width_bytes_Z width_bytes]; lia. }
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) width = true).
  { unfold Sail.is_aligned_paddr. rewrite ScalarAccessGeometry.scalar_uint64, Hrem. reflexivity. }
  assert (Hpma : pma_check_range cfg pa width AccStore false false = Some pma_mmio_attrs).
  { destruct w; vm_compute; reflexivity. }
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s true pa width
    ltac:(lia) Hregions Hsize) as (tpma & Hsail_pma).
  change (pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa width AccStore false false = Some pma_mmio_attrs) in Hpma.
  cbv beta iota zeta in Hsail_pma. rewrite Hpma, Halign in Hsail_pma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsail_pma) as Hpma_physical.
  assert (Hpriority : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) width false)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpma_physical|constructor]. }
  destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
    pa width eff AccStore Hpmp Hlegal ltac:(unfold bv_modulus; lia)) as (tpmp & Hpmp_run).
  change (sail_run handle (Sail.pmpCheck (ST.Physaddr pa) width (ST.Store ST.Data) (pmp_sail_priv eff))
    (s, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) eff pa w AccStore))
    (s, mem) tpmp) in Hpmp_run.
  rewrite Hallow in Hpmp_run.
  pose proof (sail_split_misaligned_aligned pa w 0 ST.CannotSplit Hrem) as Hsplit.
  assert (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs physical]. reflexivity. }
  destruct (sail_mem_write_ea_mmio_single handle Hnoextra pa (pmp_sail_priv eff) ST.PBMT_PMA
    (s, mem) (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0) w _ tpmp tmmio
    Halign Hpriority Hsplit Hpmp_run Hmmio) as (tea & Hea).
  destruct (sail_checked_mem_write_mmio_single_fault handle Hnoextra pa (pmp_sail_priv eff) ST.PBMT_PMA
    (s, mem) (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0) w (scalar_store_payload w source)
    (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt) _ tpmp tmmio _
    Halign Hpriority Hsplit Hpmp_run Hmmio Hwrite) as (tchecked & Hchecked).
  exists tea, (tchecked ++ []). split; [exact Hea|].
  - unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
    eapply sail_run_bind; [exact Hchecked |]. cbn beta iota zeta. constructor.
Qed.

Theorem sail_sig_translated_store_version_rejected
    va w (source : word64) ai cs priv sys pre translated ttrans tpage :
  let pa := scalar_board_sig_version_write_pa_focused in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  w <> W4 ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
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
    (translated, mem) true (translated, mem) tpage ->
  exists trace,
    sail_run handle
      (Sail.translate_and_write_value (ST.Virtaddr va) (width_bytes_Z w) (scalar_store_payload w source)
        (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)))
      (translated, mem) trace.
Proof.
  intros pa mem eff ctx Hreject Hallow Hpriv Hgva Hid Hregions Hpmp Hlegal Htranslate Hpage.
  pose proof (sail_scalar_fault_address_paged handle ai va pa pa (translated, mem) tpage Hpage) as Haddr.
  assert (Hfaultaddr : scalar_fault_address va pa pa = va).
  { unfold scalar_fault_address. now rewrite Z.sub_diag, bv_add_Z_0. }
  rewrite Hfaultaddr in Haddr.
  destruct (scalar_exact_board_sig_version_checked_store_rejected w source cs priv sys translated
    Hreject Hid Hregions Hpmp Hlegal Hallow) as (tea & twrite & Hea & Hwrite).
  fold pa mem eff in Hea, Hwrite. rewrite <- Hpriv in Hea, Hwrite.
  exact (sail_clint_translated_store_value_fault_fragment board va pa pa va (width_bytes_Z w)
    (scalar_store_payload w source) ai pre translated translated mem mem ttrans tea twrite tpage
    Hgva Htranslate Hea Hwrite Haddr).
Qed.
