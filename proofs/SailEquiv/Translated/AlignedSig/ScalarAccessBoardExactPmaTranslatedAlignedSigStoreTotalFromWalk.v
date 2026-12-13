(** * Exact generated dispatch after walking to any aligned SIG store target *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan Sv39EquivWalkRun
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation FenceEquiv
  ScalarAccessBoardExactPma ScalarAccessExecuteStore ScalarAccessDirectTranslationCache
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessBoardExactPmaSigStoreDecode
  ScalarAccessBoardExactPmaTranslatedAlignedStorePmpDeniedFromWalk
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreTotalFromWalk
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreTotalSource
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultSource
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreFromWalk
  ScalarAccessFaultAddress ScalarAccessOrdinaryTrapHandler BoardMmioTrace SailBoardInputs
  ClockBridge PCBridge IrqEquivTimerProfile.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_translated_aligned_sig_store_total_from_walk
    va pa w (source : word64) h pre tlb' walk sys :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let payload := scalar_store_payload W4 source in
  let value := le_bytes_to_word64 (word_to_le_bytes w source) in
  let allowed := pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa w AccStore in
  let target := scalar_sig_native_store_target pa w in
  let update := if allowed then
    match target with
    | ScalarSigVersion => Some (sys_sig sys)
    | ScalarSigPlatform => sail_sig_platform_write (sys_sig sys) (zext64 payload)
    | ScalarSigRejected => None
    end else None in
  let result := match update with
    | Some _ => StoreOk [] tlb'
    | None => StoreFault ExcStoreAccessFault va [] tlb'
    end in
  let response := match update with Some _ => BusOk (Z_to_bv 64 0) | None => BusFault end in
  let data := match target with ScalarSigRejected => value | _ => zext64 payload end in
  let suffix := if allowed then [(BusStore pa w data, response)] else [] in
  let projected := if allowed then [(BusStore pa w
    (match target with ScalarSigRejected => mmio_store_word w value | _ => zext64 payload end),
    response)] else [] in
  let post := match update with
    | Some sig => BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
        (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) sig
    | None => sys
    end in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  is_aligned va w = true ->
  range_contains sail_sig_base sail_sig_size pa w = true ->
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
      (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w) (scalar_store_payload w source)
        (ST.Store ST.Data) ai false false false)
      (pre, mem)
      (match update with
       | Some _ => Values.Ok true
       | None => Values.Err
           (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated))
       end)
      (written, mem) trace /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w
      (word_to_le_bytes w source) (walk ++ suffix) result /\
    bus_txns_step (bus_route_step board (MasterHart 0)) (walk ++ suffix) sys post /\
    board_mmio_trace board (walk ++ suffix) = projected /\
    match target, update with
    | ScalarSigPlatform, Some sig =>
        R_hart (set_tlb h tlb') written /\
        R_sail_board_devices
          (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
            (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) sig) written /\
        (forall r,
          r <> ST.R_bitvector_1 ST.sig_ssip -> r <> ST.R_bitvector_1 ST.sig_msip ->
          r <> ST.R_bitvector_1 ST.sig_seip -> r <> ST.R_bitvector_1 ST.sig_meip ->
          ST.register_lookup r written = ST.register_lookup r translated)
    | _, _ => written = translated
    end.
Proof.
  intros cs priv tlb eff mem ai payload value allowed target update result response data suffix projected post ctx
    Hva Hrange Hdevices Hsupervisor Hactive Htranslation Hram Hsingle Hhart Hcache Hpaging Hsatp
    Hcontrols Hid Hlegal.
  pose proof (scalar_exact_board_translated_aligned_sig_store_total_source
    va pa w source cs priv tlb tlb' walk sys Hva Hrange Htranslation Hram Hsingle) as Hsource.
  cbv zeta in Hsource.
  unfold result, suffix, projected, post, update, response, data, allowed, target.
  destruct (pmp_check (csr_pmp cs) eff pa w AccStore) eqn:Hallow.
  2: { destruct (scalar_exact_board_translated_aligned_store_pmp_denied_from_walk
      va pa w source h pre tlb' walk sys pma_mmio_attrs Hva Hactive Htranslation Hram Hsingle
      (scalar_exact_board_sig_store_aperture_pma pa w Hrange) Hallow
      Hhart Hcache Hpaging Hsatp Hcontrols Hlegal)
      as (translated & ttrans & trace & Hptw & Htranslated & Hdata_cache & Hframe & Hrun & _).
    exists translated, translated, ttrans, trace.
    refine (conj Hptw (conj Htranslated (conj Hdata_cache (conj Hframe (conj Hrun _))))).
    fold cs priv tlb eff in Hsource. rewrite Hallow in Hsource.
    destruct Hsource as (Hstore & Hroute & Htrace).
    refine (conj Hstore (conj Hroute (conj Htrace _))).
    destruct (scalar_sig_native_store_target pa w); reflexivity. }
  destruct (scalar_sig_native_store_target pa w) eqn:Htarget.
  - apply scalar_sig_native_store_version in Htarget. destruct Htarget as [-> ->].
    destruct (scalar_exact_board_translated_aligned_sig_store_from_walk
      va source h pre tlb' walk sys Hva Hactive Htranslation Hram Hsingle Hallow
      Hhart Hcache Hpaging Hsatp Hcontrols Hid Hlegal)
      as (translated & ttrans & trace & Hptw & Htranslated & Hdata_cache &
        Hframe & Hrun & HsourceOk & Hroute & Hmmio).
    exists translated, translated, ttrans, trace.
    refine (conj Hptw (conj Htranslated (conj Hdata_cache (conj Hframe (conj Hrun _))))).
    replace (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint sys)
      (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)) with sys by (destruct sys; reflexivity).
    exact (conj HsourceOk (conj Hroute (conj Hmmio eq_refl))).
  - apply scalar_sig_native_store_platform in Htarget. destruct Htarget as [-> ->].
    destruct (scalar_exact_board_translated_aligned_sig_platform_store_total_from_walk
      va source h pre tlb' walk sys Hva Hdevices Hsupervisor Hactive Htranslation Hram Hsingle
      Hhart Hcache Hpaging Hsatp Hcontrols Hid Hlegal) as
      (translated & written & ttrans & trace & Hptw & Htranslated & Hdata_cache & Hframe & Hrun & Hpost).
    cbv zeta in Hrun, Hpost. fold cs priv eff in Hrun, Hpost.
    rewrite Hallow in Hrun, Hpost.
    exists translated, written, ttrans, trace.
    refine (conj Hptw (conj Htranslated (conj Hdata_cache (conj Hframe (conj Hrun _))))).
    fold cs priv tlb eff in Hsource. rewrite Hallow in Hsource.
    destruct Hsource as (Hstore & Hroute & Htrace).
    exact (conj Hstore (conj Hroute (conj Htrace Hpost))).
  - destruct (scalar_exact_board_translated_aligned_sig_store_device_fault_from_walk
      va pa w source h pre tlb' walk sys Hva Hrange Hactive Htranslation Hram Hsingle Hallow Htarget
      Hhart Hcache Hpaging Hsatp Hcontrols Hid Hlegal)
      as (translated & ttrans & trace & Hptw & Htranslated & Hdata_cache & Hframe &
        Hrun & Hstore & Hroute & Hmmio).
    exists translated, translated, ttrans, trace.
    exact (conj Hptw (conj Htranslated (conj Hdata_cache (conj Hframe (conj Hrun
      (conj Hstore (conj Hroute (conj Hmmio eq_refl)))))))).
Qed.
