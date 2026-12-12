(** * Bare compressed FSD to SIG version with PMP denial *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps Decode PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome SailMacroOutcome SailBridge
  BoundaryOutcomeAgreement
  SailScalarPhysicalBus
  ScalarAccessSourceFpStoreFault
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessBoardExactPmaFpBareAlignedStoreProtection
  ScalarAccessBoardExactPmaObservedRvcFpSigStoreWidthFaultSchedule HartStateEquiv
  ScalarAccessPaging ScalarAccessBoardExactPma Sv39EquivPmpScan BoardMmioTrace
  ScalarAccessBareTranslation ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaTranslatedHighSigStoreRejectedChecked
  ScalarAccessBoardExactPmaSigStoreDecode
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultSource
  ScalarAccessBoardExactPmaClintTranslatedSplitStoreDeviceVirtual
  ScalarAccessBoardExactPmaFpTranslatedSigVersionStoreWidthFaultBody
  ScalarAccessSetupPmm ScalarAccessPmaRangeComposition FloatEquiv_Freg
  ScalarAccessFpStoreExecution ScalarAccessVirtualEntry ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardMisaProfile ScalarAccessSourceTranslation.
From RocqVMProofs.SailEquiv Require Import MemComposition SailPhysicalBus ScalarAccessActiveRvcInversion
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation SailBoardInputs.
From RocqVMProofs.SailEquiv Require Import ScalarAccessDirectTranslationCache.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPointerMask.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslationReflect PmpEquiv ScalarAccessFaultAddress ScalarAccessBoardExactPmaBareLoadDenial ScalarAccessSourceGeometry ScalarAccessAlignedSource.
From RocqVMProofs.SailEquiv Require Import SailRun PCBridge ClockBridge.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExecuteStore.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition rvc_bare_sig_board := sail_rva20s64_board_config 0x80000000.
Local Definition rvc_bare_sig_cfg := board_to_platform_cfg rvc_bare_sig_board 0.
Local Definition rvc_bare_sig_bus := bus_route_step rvc_bare_sig_board (MasterHart 0).

Lemma scalar_rvc_bare_sig_store_width_rejected :
  scalar_sig_native_store_target scalar_board_sig_version_write_pa_focused W8 =
    ScalarSigRejected.
Proof. vm_compute. reflexivity. Qed.

(** Bare W8 store: translation is identity, PMP permits the access, and the
    SIG version device rejects the width during mem_write_value. *)
Theorem scalar_exact_board_bare_sig_fsd_rejected_vmem_write_addr
    h sys (imm : bv 12) (rs src : reg_id) entry :
  let board := rvc_bare_sig_board in
  let handle := sail_scalar_physical_effects board in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let pa := scalar_board_sig_version_write_pa_focused in
  let value := read_freg h src in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  va = pa ->
  is_aligned va W8 = true ->
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff pa W8 AccStore = true ->
  scalar_source_single_hart sys ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  R_hart h entry ->
  R_scalar_direct_translation_cache (hart_tlb h) entry ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry)) ('b"1") = true ->
  scalar_pmm_disabled entry eff ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
  scalar_exact_board_sv39_controls 0x80000000 entry ->
  exists trace,
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) 8 (scalar_store_payload W8 value)
        (ST.Store ST.Data)
        {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
           ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
        false false false)
      (entry, mem)
      (Values.Err (ST.Trap (ST.register_lookup ClockBridge.sail_priv_reg entry,
        scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va, sail_pc entry)))
      (entry, mem) trace.
Proof.
  intros board handle cs priv eff va pa value mem Hva Halign Hbare Hallow
    Hsingle Hpaging Hsatp Hstatus Hlegal Hentry Hcache HS Hpmm Hhartid Hcontrols.
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  pose proof (scalar_paging_registers_from_hart h entry eff Hentry Hpaging Hsatp) as Hregisters.
  destruct (sail_scalar_access_setup_from_pmm_profile board h entry mem true W8 rs imm
    Hentry Hstatus Hregisters HS Hpmm) as (tinfo & taddr & tpage & Hinfo & Haddr & Hpage).
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (entry, mem) (translation_active cs eff) (entry, mem) tpage) in Hpage.
  rewrite Hbare in Hpage.
  destruct (sail_scalar_translate_bare board cs eff va (ST.Store ST.Data)
      entry mem Hregisters Hbare eq_refl) as (ttrans & Htranslate).
  rewrite Hva in Htranslate at 2.
  change (sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data)
    (ST.AccessInfo_eff_privilege ai)) (entry, mem)
    (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (entry, mem) ttrans) in Htranslate.
  assert (Hpriv : ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff) by reflexivity.
  destruct (scalar_exact_board_sig_version_checked_store_rejected W8 value cs priv sys entry
    ltac:(discriminate) Hhartid
    (scalar_exact_board_sv39_pma _ _ Hcontrols)
    (R_hart_pmp _ _ Hentry) Hlegal Hallow) as (tea & twrite & Hea & Hwrite).
  fold pa mem eff in Hea, Hwrite. rewrite <- Hpriv in Hea, Hwrite.
  destruct (sail_bare_load_fragment_fault_address board entry mem ai va va tpage Hpage)
    as (texception & Haddress).
  rewrite Hva in Haddress at 2.
  rewrite Hva in Haddress at 2.
  change (sail_run handle
    (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr pa) (ST.Physaddr pa))
    (entry, mem) va (entry, mem) texception) in Haddress.
  destruct (sail_scalar_virtual_ranges_agree va false W8) as (first & second & Hsplit & Hplan).
  assert (Hsingle_range : scalar_virtual_ranges false va W8 = [(va, width_bytes W8)]).
  { rewrite Hplan. destruct (false && (second >? 0))%bool; cbn; reflexivity. }
  destruct (@sail_vmem_write_addr_single_fragment_value_fault board entry entry entry
    mem mem va pa pa va W8 value ai false tpage ttrans tea twrite texception Hsingle_range
    ltac:(unfold Sail.access_is_gva, ai; destruct eff; reflexivity)
    Hpage Htranslate Hea Hwrite Haddress) as (trace & Hrun).
  exists trace. exact Hrun.
Qed.

(** The source machine classifies the aligned bare W8 store as a PMA access
    fault at the SIG register, since the board exposes only narrower accesses. *)
Theorem scalar_source_bare_sig_fsd_store_fault
    cs priv tlb va (source : word64) :
  is_aligned va W8 = true ->
  translation_active cs (effective_priv cs priv AccStore) = false ->
  translate_addr_direct rvc_bare_sig_cfg cs tlb priv AccStore va []
    (TransOk scalar_board_sig_version_write_pa_focused tlb) ->
  pma_check_access rvc_bare_sig_cfg scalar_board_sig_version_write_pa_focused
    W8 AccStore false false = None ->
  store_scalar_using translate_addr_direct rvc_bare_sig_cfg cs priv [] tlb va W8
    (word_to_le_bytes W8 source) []
    (StoreFault ExcStoreAccessFault va [] tlb).
Proof.
  intros Halign Hbare Htranslate Hpma.
  unfold store_scalar_using.
  rewrite Halign, andb_false_r, split_access_chunks_aligned.
  - eapply StoreChunks_Fault.
    eapply StoreChunk_PmpPmaFault with (pa := scalar_board_sig_version_write_pa_focused)
      (tlb' := tlb).
    + exact Htranslate.
    + right. exact Hpma.
  - now apply ScalarAccessAlignedSource.scalar_aligned_remainder.
Qed.

Theorem scalar_source_bare_sig_fsd_store_width_fault
    cs priv tlb va (source : word64) sys :
  is_aligned va W8 = true ->
  translation_active cs (effective_priv cs priv AccStore) = false ->
  va = scalar_board_sig_version_write_pa_focused ->
  pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) va W8 AccStore = true ->
  scalar_source_single_hart sys ->
  store_scalar_using translate_addr_direct rvc_bare_sig_cfg cs priv [] tlb va W8
    (word_to_le_bytes W8 source)
    [(BusStore scalar_board_sig_version_write_pa_focused W8
      (le_bytes_to_word64 (word_to_le_bytes W8 source)), BusFault)]
    (StoreFault ExcStoreAccessFault va [] tlb) /\
  bus_txns_step rvc_bare_sig_bus
    [(BusStore scalar_board_sig_version_write_pa_focused W8
      (le_bytes_to_word64 (word_to_le_bytes W8 source)), BusFault)] sys sys.
Proof.
  intros Halign Hbare Hsig Hallow Hsingle.
  assert (Htranslate : translate_addr_direct rvc_bare_sig_cfg cs tlb priv AccStore va []
      (TransOk scalar_board_sig_version_write_pa_focused tlb)).
  { rewrite <- Hsig. apply TransDirect_Bare. exact Hbare. }
  assert (Hallow_pa : pmp_check (csr_pmp cs) (effective_priv cs priv AccStore)
      scalar_board_sig_version_write_pa_focused W8 AccStore = true).
  { rewrite <- Hsig. exact Hallow. }
  pose proof (scalar_exact_board_translated_aligned_sig_store_device_fault_source
    va scalar_board_sig_version_write_pa_focused W8 source cs priv tlb tlb [] sys
    Halign (ltac:(vm_compute; reflexivity))
    ltac:(exact Htranslate)
    ltac:(constructor) Hsingle scalar_rvc_bare_sig_store_width_rejected)
    as (Hstore & Hroute & _).
  rewrite Hallow_pa in Hstore, Hroute.
  exact (conj Hstore Hroute).
Qed.

(** A PMP-denied bare W8 store to the SIG version register produces no data
    transaction.  The compressed fetch and retirement schedule remain labelled
    normally; the source trap records the original aligned address. *)
Theorem scalar_source_rvc_fsd_bare_sig_version_pmp_fault_schedule `{FloatOps}
    h s initial after_fetch final irqs mtime rs src (imm : bv 12) half
    fetch_txns tlb ic walk :
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let source := read_freg h src in
  let trapped := apply_trap (set_sbuf (set_icache (set_tlb h tlb) ic) []) false
    (exception_code ExcStoreAccessFault) va in
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_sbuf h = [] ->
  fp_enabled (hart_csr h) = true ->
  decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) ->
  fetch_instr_using translate_addr_direct rvc_bare_sig_cfg h fetch_txns
    (FetchOk 2 (zext32 half) (Some (I_FStore Fp64 rs src (sext64 imm))) tlb ic) ->
  hart_tlb h = tlb ->
  is_aligned va W8 = true ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccStore) = false ->
  va = scalar_board_sig_version_write_pa_focused ->
  R_hart h s ->
  scalar_paging_registers (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccStore)
    s ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions)
    s =
      scalar_exact_board_pma_regions 0x80000000 ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  pmp_check (csr_pmp (hart_csr h))
    (effective_priv (hart_csr h) (hart_priv h) AccStore) va W8 AccStore = false ->
  bus_txns_step (ram_bus_step (vb_ram_base rvc_bare_sig_board)
    (vb_ram_size rvc_bare_sig_board)) walk (sys_ram after_fetch) (sys_ram after_fetch) ->
  bus_txns_step rvc_bare_sig_bus fetch_txns initial after_fetch ->
  bus_txns_step rvc_bare_sig_bus (scalar_drain_txns (hart_sbuf trapped)) after_fetch final ->
  hart_labeled_macro_step translate_addr_direct rvc_bare_sig_cfg irqs mtime rvc_bare_sig_bus h initial
    (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) va)
      ((fetch_txns ++ []) ++ scalar_drain_txns (hart_sbuf trapped)))
    (set_sbuf trapped []) final /\
  bus_txns_step rvc_bare_sig_bus [] after_fetch after_fetch /\
  board_mmio_trace rvc_bare_sig_board [] = [].
Proof.
  intros va source trapped Hwait Hnone Hempty Hfp Hdecode Hfetch Htlb Halign Hbare Hsig
    Hhart Hpaging Hpma Hlegal Hpmp Hwalk Hfetch_bus Hdrain.
  subst tlb.
  pose proof (scalar_exact_board_fp_bare_aligned_store_protection_denied
    initial h s
    (bv_add (read_xreg h rs) (sext64 imm)) W8 source
    Halign Hbare Hhart Hpaging Hpma Hlegal (or_introl Hpmp)) as (write_trace & _ & Hstore).
  assert (Hstore_fetch_tlb : store_scalar_using translate_addr_direct rvc_bare_sig_cfg
    (hart_csr h) (hart_priv h) [] (hart_tlb h) (bv_add (read_xreg h rs) (sext64 imm)) W8
    (word_to_le_bytes W8 source) []
    (StoreFault ExcStoreAccessFault (bv_add (read_xreg h rs) (sext64 imm)) [] (hart_tlb h))).
  { exact Hstore. }
  assert (Hempty_data : bus_txns_step rvc_bare_sig_bus [] after_fetch after_fetch)
    by constructor.
  pose proof (scalar_source_fp_store_fault_from_served_data_at
    rvc_bare_sig_cfg irqs mtime rvc_bare_sig_bus h initial after_fetch after_fetch final
    Fp64 rs src (sext64 imm) (zext32 half) 2 (hart_tlb h) ic (hart_tlb h) [] fetch_txns []
    ExcStoreAccessFault (bv_add (read_xreg h rs) (sext64 imm))
    Hwait Hnone Hempty Hfp Hfetch Hstore_fetch_tlb Hfetch_bus Hempty_data Hdrain) as Hmacro.
  split; [|split; [exact Hempty_data|reflexivity]].
  exact Hmacro.
Qed.

(** Bare identity translation specializes the checked SIG W8 device rejection
    route: the SIG version register accepts W4, so a PMP-allowed C.FSD raises
    a store access fault after the compressed fetch, with no translation walk. *)
Theorem scalar_source_rvc_fsd_bare_sig_width_fault_schedule `{FloatOps}
    h s initial after_fetch final irqs mtime rs src (imm : bv 12) half
    fetch_txns tlb ic :
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let trapped := apply_trap
    (set_sbuf (set_icache (set_tlb h tlb) ic) []) false
    (exception_code ExcStoreAccessFault) va in
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_sbuf h = [] ->
  fp_enabled (hart_csr h) = true ->
  decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) ->
  fetch_instr_using translate_addr_direct rvc_bare_sig_cfg h fetch_txns
    (FetchOk 2 (zext32 half) (Some (I_FStore Fp64 rs src (sext64 imm))) tlb ic) ->
  is_aligned va W8 = true ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccStore) = false ->
  scalar_paging_registers (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccStore) s ->
  va = scalar_board_sig_version_write_pa_focused ->
  pmp_check (csr_pmp (hart_csr h))
    (effective_priv (hart_csr h) (hart_priv h) AccStore)
    scalar_board_sig_version_write_pa_focused W8 AccStore = true ->
  scalar_source_single_hart after_fetch ->
  bus_txns_step rvc_bare_sig_bus fetch_txns initial after_fetch ->
  bus_txns_step rvc_bare_sig_bus
    (scalar_drain_txns (hart_sbuf trapped)) after_fetch final ->
  hart_labeled_macro_step translate_addr_direct rvc_bare_sig_cfg irqs mtime rvc_bare_sig_bus h initial
    (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) va)
      ((fetch_txns ++ ([] ++ [(BusStore scalar_board_sig_version_write_pa_focused W8
        (le_bytes_to_word64 (word_to_le_bytes W8 (read_freg h src))), BusFault)])) ++
        scalar_drain_txns (hart_sbuf trapped)))
    (set_sbuf trapped []) final /\
  bus_txns_step rvc_bare_sig_bus
    ([] ++ [(BusStore scalar_board_sig_version_write_pa_focused W8
      (le_bytes_to_word64 (word_to_le_bytes W8 (read_freg h src))), BusFault)])
    after_fetch after_fetch /\
  board_mmio_trace rvc_bare_sig_board
    ([] ++ [(BusStore scalar_board_sig_version_write_pa_focused W8
      (le_bytes_to_word64 (word_to_le_bytes W8 (read_freg h src))), BusFault)]) =
    [(BusStore scalar_board_sig_version_write_pa_focused W8
      (mmio_store_word W8 (le_bytes_to_word64
        (word_to_le_bytes W8 (read_freg h src)))), BusFault)].
Proof.
  intros va trapped Hwait Hnone Hempty Hfp Hdecode Hfetch Halign Hbare Hpaging Hsig Hpmp
    Hsingle Hfetch_bus Hdrain.
  assert (Htranslate : translate_addr_direct rvc_bare_sig_cfg (hart_csr h) tlb
    (hart_priv h) AccStore va [] (TransOk va tlb)).
  { apply TransDirect_Bare. exact Hbare. }
  assert (Htranslate_sig : translate_addr_direct rvc_bare_sig_cfg (hart_csr h) tlb
    (hart_priv h) AccStore va []
    (TransOk scalar_board_sig_version_write_pa_focused tlb)).
  { rewrite <- Hsig. exact Htranslate. }
  assert (Hwalk : bus_txns_step
    (ram_bus_step (vb_ram_base rvc_bare_sig_board) (vb_ram_size rvc_bare_sig_board))
    [] (sys_ram after_fetch) (sys_ram after_fetch)) by constructor.
  pose proof (scalar_source_rvc_fsd_sig_width_fault_schedule
    h initial after_fetch final irqs mtime rs src imm half fetch_txns [] tlb tlb ic
    Hwait Hnone Hempty Hfp Hdecode Hfetch Halign Htranslate_sig Hpmp Hwalk Hsingle
    Hfetch_bus Hdrain) as Hschedule.
  exact Hschedule.
Qed.

(** Observed matcher for the bare PMP-allowed branch.  It narrows the checked
    SIG width-fault observation to identity translation at the SIG version
    register.  The shared I_FStore decode covers C.FSD and C.FSDSP. *)
Theorem scalar_rvc_fsd_bare_sig_width_fault_observed_matcher `{FloatOps}
    (board : VirtBoardConfig) step_no h s s_irq sampled mem fetched half rs src (imm : bv 12)
    compressed fetch_txns tlb_fetch ic t_fetch observed executed t_active
    reported body mem_after t_update t_irq t_write waiting final final_mem trace
    (initial_sys after_fetch_sys source_final : SysState) (irqs : IrqLines)
    (mtime : word64) walk tlb_data :
  scalar_rvc_fsd_sig_width_fault_observed_admission board step_no h s s_irq
    sampled mem fetched half rs src imm compressed fetch_txns tlb_fetch ic t_fetch
    observed executed t_active reported body mem_after t_update t_irq t_write waiting final
    final_mem trace initial_sys after_fetch_sys source_final irqs mtime walk tlb_data ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccStore) = false ->
  bv_add (read_xreg h rs) (sext64 imm) = scalar_board_sig_version_write_pa_focused ->
  walk = [] ->
  tlb_data = tlb_fetch ->
  sail_macro_observes_hart_outcome
      (sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000))
      step_no false s mem waiting trace (sail_exception_outcome reported) /\
  exists routed,
    hart_labeled_macro_step translate_addr_direct
      rvc_bare_sig_cfg irqs mtime rvc_bare_sig_bus
      h initial_sys routed
        (set_sbuf (apply_trap
          (set_sbuf (set_icache (set_tlb h tlb_data) ic) []) false
          (exception_code ExcStoreAccessFault) (bv_add (read_xreg h rs) (sext64 imm))) [])
        source_final /\
  board_mmio_trace rvc_bare_sig_board
      (walk ++ [(BusStore scalar_board_sig_version_write_pa_focused W8
        (le_bytes_to_word64 (word_to_le_bytes W8 (read_freg h src))), BusFault)]) =
      [(BusStore scalar_board_sig_version_write_pa_focused W8
        (mmio_store_word W8 (le_bytes_to_word64
          (word_to_le_bytes W8 (read_freg h src)))), BusFault)].
Proof.
  intros Hadmit Hbare Hsig Hwalk Htlb.
  eapply scalar_rvc_fsd_sig_width_fault_observed_matcher.
  exact Hadmit.
Qed.
