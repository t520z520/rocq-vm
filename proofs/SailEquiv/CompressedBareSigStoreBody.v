(** * Compressed C.SW execution through the Bare SIG write registers. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  ScalarAccessBoardExactPmaIntegerBareSigPlatformStoreBody
  ScalarAccessBoardExactPmaIntegerBareSigVersionStoreBody
  SailScalarPhysicalBus HartStateEquiv PmpEquiv FenceEquiv
  Sv39EquivPmpScan ScalarAccessPmaRangeComposition ScalarAccessBoardExactPma ScalarAccessExecuteStore
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessBoardExactPmaCheckedMmioStoreAt
  ScalarAccessBoardExactPmaSigPlatformStoreAccepted
  ScalarAccessBoardExactPmaClintTranslatedAlignedStoreSuccessVirtual SigEquiv IrqEquivTimerProfile
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreAcceptedFromWalk ScalarAccessSetupPmm
  ScalarAccessVirtualEntry ScalarAccessBareTranslation ScalarAccessPaging ScalarAccessDirectTranslationCache
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessPointerMask ScalarPagingProfilePreservation
  SatpModePreservation ScalarMstatusModePreservation ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreSource
  ScalarAccessBoardSigHartFrame ScalarAccessFpStoreExecution ScalarAccessFpLoadExecution FloatEquiv_Freg
  SailBoardInputs ScalarAccessBoardCachePostlude XRegBridge BoardMmioTrace ScalarAccessSourceBoardMacro
  ScalarAccessRvcOrdinaryStoreDecode.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_compressed_bare_aligned_sig_store_execution_body
    h sys (half : word16) sig entry :
  let encoding := rvc_ordinary_store_encoding half in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let imm := rvc_store_offset encoding in
  let rs1 := rvc_store_base encoding in
  let rs2 := rvc_store_data_register encoding in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let value := read_xreg h rs2 in
  let post :=
    BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint sys)
      (sys_plic sys) (sys_uart sys) (sys_blk sys) sig in
  rvc_ordinary_store_bits half ->
  rvc_store_width encoding = W4 ->
  ((va = scalar_board_sig_platform_write_pa_focused /\
    sail_sig_platform_write (sys_sig sys) (zext64 (scalar_store_payload W4 value)) = Some sig) \/
   (va = scalar_board_sig_version_write_pa_focused /\ sig = sys_sig sys)) ->
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff va W4 AccStore = true ->
  scalar_source_single_hart sys -> hart_scalar_paging_profile h ->
  hart_satp_mode_legal h -> scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  R_hart h entry -> R_sail_board_devices sys entry ->
  R_scalar_direct_translation_cache tlb entry ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa entry)) ('b"1") = true ->
  scalar_pmm_disabled entry eff ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
  scalar_exact_board_sv39_controls 0x80000000 entry ->
  exists written trace,
    sail_run handle (Sail.execute_STORE imm (ST.Regidx rs2) (ST.Regidx rs1) 4)
      (entry, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) Sail.RETIRE_SUCCESS
      (written, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) trace /\
    R_hart (set_tlb h tlb) written /\
    R_sail_board_devices post written /\
    R_scalar_direct_translation_cache tlb written /\
    (forall r, r <> sail_tlb_reg -> r <> ST.R_bitvector_1 ST.sig_ssip ->
      r <> ST.R_bitvector_1 ST.sig_msip -> r <> ST.R_bitvector_1 ST.sig_seip ->
      r <> ST.R_bitvector_1 ST.sig_meip ->
      ST.register_lookup r written = ST.register_lookup r entry) /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va W4
      (word_to_le_bytes W4 value)
      [(BusStore va W4 (zext64 (scalar_store_payload W4 value)), BusOk (Z_to_bv 64 0))]
      (StoreOk [] tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      [(BusStore va W4 (zext64 (scalar_store_payload W4 value)), BusOk (Z_to_bv 64 0))]
      sys post /\
    board_mmio_trace board
      [(BusStore va W4 (zext64 (scalar_store_payload W4 value)), BusOk (Z_to_bv 64 0))] =
      [(BusStore va W4 (zext64 (scalar_store_payload W4 value)), BusOk (Z_to_bv 64 0))].
Proof.
  intros encoding cs priv tlb eff imm rs1 rs2 va value post Hform Hwidth Hroute Hbare
    Hallow Hsingle Hpaging Hsatp Hstatus Hlegal Hhart Hdevices Hcache HS Hpmm Hhartid Hcontrols.
  destruct Hroute as [[Hva Hwrite] | [Hva Hversion]].
  - rewrite Hva. rewrite Hva in Hallow.
    pose proof (scalar_exact_board_integer_bare_aligned_sig_platform_store_body
      h sys imm rs1 rs2 sig Hva Hwrite Hbare Hallow Hsingle Hpaging Hsatp Hstatus Hlegal
      entry Hhart Hdevices Hcache HS Hpmm Hhartid Hcontrols) as Hbody.
    fold va in Hbody. rewrite Hva in Hbody. exact Hbody.
  - rewrite Hva. rewrite Hva in Hallow. subst sig. unfold post.
    replace (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint sys)
      (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)) with sys
      by (destruct sys; reflexivity).
    pose proof (scalar_exact_board_integer_bare_aligned_sig_version_store_body
      h sys imm rs1 rs2 Hva Hbare Hallow Hsingle Hpaging Hsatp Hstatus Hlegal
      entry Hhart Hdevices Hcache HS Hpmm Hhartid Hcontrols) as Hbody.
    fold va in Hbody. rewrite Hva in Hbody. exact Hbody.
Qed.
