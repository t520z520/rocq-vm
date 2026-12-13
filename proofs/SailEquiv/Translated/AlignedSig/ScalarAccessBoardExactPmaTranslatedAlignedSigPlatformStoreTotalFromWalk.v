(** * Actual page-table reads and a state-changing aligned SIG platform store *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ClockBridge PCBridge HartStateEquiv PmpEquiv Sv39EquivPmpScan Sv39EquivWalkRun
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation FenceEquiv
  ScalarAccessBoardExactPma ScalarAccessExecuteStore ScalarAccessDirectTranslationCache
  ScalarAccessStoreMacro ScalarAccessBoardDeviceWordPayload
  ScalarAccessBoardExactPmaBareDeviceStoreWidth MemComposition
  ScalarAccessSourceTranslation ScalarAccessSourceBoardMacro RamChunks BoardMmioTrace Sv39EquivWalkBody
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreSource
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreAcceptedFromWalk
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreReservedFromWalk
  ScalarAccessBoardExactPmaTranslatedAlignedStorePmpDeniedFromWalk
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreTotalSource
  ScalarAccessBoardSigHartFrame SailBoardInputs ClintEquiv_Profile SigEquiv IrqEquivTimerProfile
  ScalarAccessOrdinaryTrapHandler.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_aligned_sig_platform_store_total_from_walk
    va (source : word64) h pre tlb' walk sys :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let pa := scalar_board_sig_platform_write_pa_focused in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let allowed := pmp_check (csr_pmp cs) eff pa W4 AccStore in
  let update := if allowed then sail_sig_platform_write (sys_sig sys)
    (zext64 (scalar_store_payload W4 source)) else None in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  is_aligned va W4 = true ->
  R_sail_board_devices sys pre ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa pre)) ('b"1") = true ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  R_hart h pre ->
  R_scalar_direct_translation_cache tlb pre ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 pre ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) pre = Z_to_bv 64 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists translated written ttrans trace,
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans = walk /\
    R_hart (set_tlb h tlb') translated /\
    R_scalar_direct_translation_cache tlb' translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r pre) /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) 4 (scalar_store_payload W4 source)
        (ST.Store ST.Data) ai false false false)
      (pre, mem)
      (match update with
       | Some _ => Values.Ok true
       | None => Values.Err
           (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated))
       end)
      (written, mem) trace /\
    match update with
    | Some sig =>
        R_hart (set_tlb h tlb') written /\
        R_sail_board_devices
          (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
            (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) sig) written /\
        (forall r,
          r <> ST.R_bitvector_1 ST.sig_ssip -> r <> ST.R_bitvector_1 ST.sig_msip ->
          r <> ST.R_bitvector_1 ST.sig_seip -> r <> ST.R_bitvector_1 ST.sig_meip ->
          ST.register_lookup r written = ST.register_lookup r translated)
    | None => written = translated
    end.
Proof.
  intros cs priv tlb eff pa mem ai allowed update ctx Hva Hdevices Hsupervisor
    Hactive Htranslation Hram Hsingle Hhart Hcache Hpaging Hsatp Hcontrols Hid Hlegal.
  unfold update, allowed.
  destruct (pmp_check (csr_pmp cs) eff pa W4 AccStore) eqn:Hallow.
  - destruct (sail_sig_platform_write (sys_sig sys)
      (zext64 (scalar_store_payload W4 source))) as [sig |] eqn:Hword.
    + destruct (scalar_exact_board_translated_aligned_sig_platform_store_accepted_from_walk
        va source sig h pre tlb' walk sys Hva Hword Hdevices Hsupervisor Hactive Htranslation Hram
        Hsingle Hallow Hhart Hcache Hpaging Hsatp Hcontrols Hid Hlegal)
        as (translated & written & ttrans & trace & Hptw & Htranslated & Hdata_cache &
          Hframe & Hrun & Hwritten & Hdevices' & Hsigframe & _).
      exists translated, written, ttrans, trace.
      exact (conj Hptw (conj Htranslated (conj Hdata_cache (conj Hframe
        (conj Hrun (conj Hwritten (conj Hdevices' Hsigframe))))))).
    + destruct (scalar_exact_board_translated_aligned_sig_platform_store_reserved_from_walk
        va source h pre tlb' walk sys Hva Hactive Htranslation Hram Hsingle Hallow Hword
        Hhart Hcache Hpaging Hsatp Hcontrols Hid Hlegal)
        as (translated & ttrans & trace & Hptw & Htranslated & Hdata_cache & Hframe & Hrun & _).
      exists translated, translated, ttrans, trace.
      exact (conj Hptw (conj Htranslated (conj Hdata_cache (conj Hframe (conj Hrun eq_refl))))).
  - destruct (scalar_exact_board_translated_aligned_store_pmp_denied_from_walk
      va pa W4 source h pre tlb' walk sys pma_mmio_attrs Hva Hactive Htranslation Hram
      Hsingle eq_refl Hallow Hhart Hcache Hpaging Hsatp Hcontrols Hlegal)
      as (translated & ttrans & trace & Hptw & Htranslated & Hdata_cache & Hframe & Hrun & _).
    exists translated, translated, ttrans, trace.
    exact (conj Hptw (conj Htranslated (conj Hdata_cache (conj Hframe (conj Hrun eq_refl))))).
Qed.
