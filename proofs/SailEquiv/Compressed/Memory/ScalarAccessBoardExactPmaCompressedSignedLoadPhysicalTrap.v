(** * Reflect an observed physical protection traps of aligned paged compressed LOADs *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart PMP Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv MachineRegisterEquiv PCBridge ClockBridge FenceEquiv
  MemComposition LrScEquiv SigEquiv ICacheBoundary SailBoardInputs IrqEquivTimerProfile
  IrqEquivSourceMipBridge IrqEquivUpdateFull PmpEquiv Sv39EquivWalkRun
  ScalarAccessUpdateMip SailIrqUpdate JumpAlignment RvcAddiComposition
  ScalarAccessDirectTranslationCache ScalarAccessBoardCachePostlude
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ScalarAccessPointerMask Sv39EquivPmpScan Sv39EquivWalkBody ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessSourceRamTrace RamChunks ScalarAccessAlignedVirtualLoad ScalarAccessTranslatedAlignment
  ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardSourceTranslationFault
  ScalarAccessBoardExactPmaObservedSingletonLoadTranslationTrap
  ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect
  ScalarAccessBoardExactPmaLoadTranslationErrorReflect
  ScalarAccessBoardExactPmaLoadTranslationContext ScalarAccessBoardExactPmaTrapExcinstOffsetFinalize
  ScalarAccessCounterGates
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule
  ScalarAccessSourceBoardMacro ScalarAccessBoardSoftwareMip
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaObservedTrapFetchMatch
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessSourceLoadTrapLength ScalarAccessBoardExactPmaLoadBoardFinishLength
  ScalarAccessBoardExactPmaCompressedLoadReflect ScalarAccessActiveRvcInversion
  ScalarAccessExecuteLoadInversion.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTranslation
  ScalarAccessSourceTranslation ScalarAccessPaging
  ScalarAccessAlignedRange
  ScalarAccessSourceTranslationDeterminism ScalarAccessBoardExactPmaLoadProtectionErrorReflect.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_aligned_compressed_signed_load_physical_trap_reflects `{FloatOps}
    initial_ram disk sectors sys h s step_no half tlb1 ic1 fetch_txns fetched t_fetch
    waiting final final_mem trace cause trap_address
    (instruction : ST.instruction) w rs rd (imm : mword 12) walk pa tlb_data :
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  let h_read := set_icache (set_tlb h tlb1) ic1 in
  let redirected := ST.LOAD (imm, ST.Regidx rs, ST.Regidx rd, false, width_bytes_Z w) in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let info := active_rvc_redirect_info half sampled instruction redirected false in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  (sail_misa_c_enabled fetched ->
    decode16 half = Some (I_Load w true rd rs (sext64 imm)) /\
    (exists tr, sail_run (with_registers reject_effects) (Sail.ext_decode_compressed half)
      fetched instruction fetched tr) /\
    Sail.execute instruction = ST.returnM (ST.ExecuteAs redirected)) ->
  scalar_exact_board_fetch_match h sampled rom ram fetch_txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1)
    (ST.F_RVC half) tlb1 fetched t_fetch ->
  is_aligned va w = true ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb1 priv AccLoad va walk (TransOk pa tlb_data) ->
  bus_txns_step bus walk ram ram ->
  (pma_check_access cfg pa w AccLoad false false = None \/
   sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = true) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false cause trap_address) ->
  exists translated reported t_translate t_active,
    let h_data := set_tlb h_read tlb_data in
    let htrap := apply_trap h_data false (exception_code ExcLoadAccessFault) va in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    HTrap false cause trap_address = HTrap false (exception_code ExcLoadAccessFault) va /\
    fetch_instr_direct cfg h fetch_txns
      (FetchOk 2 (zext32 half) (Some (I_Load w true rd rs (sext64 imm))) tlb1 ic1) /\
    sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
      (entry, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) t_translate /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) t_translate = walk /\
    sail_run handle (Sail.run_hart_active step_no)
      (sampled, mem)
      (ST.Step_Execute
        (ST.Trap (ST.register_lookup sail_priv_reg translated, reported, sail_pc translated), info))
      (translated, mem) t_active /\
    load_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) tlb1
      va w walk (LoadFault ExcLoadAccessFault va tlb_data) /\
    (pmp_check (csr_pmp cs) eff pa w AccLoad = false \/
     pma_check_access cfg pa w AccLoad false false = None) /\
    hart_tlb htrap = tlb_data /\ hart_icache htrap = ic1 /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) va)
        (fetch_txns ++ walk)) htrap ram /\
    waiting = false /\ final_mem = mem /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final htrap final /\
    scalar_board_controls_preserved s final.
Proof.
  intros rom ram mem s_irq sampled entry h_read redirected va cs priv eff irqs mtime info ai
    Hinvariant Hdecode Hmatch Haligned Hpaged Hsource_data Hwalk Hroute Hmacro Hobserve.
  pose proof Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof Hmatch as (Hraw_fetch & Hfetch_bus & _ & Hsail_fetch & Hfetched & Hfetch_cache & Hfetch_frame).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite Hmisa; reflexivity).
  assert (HC : sail_misa_c_enabled fetched).
  { change (Sail._get_Misa_C (ST.register_lookup SailPostlude.sail_misa_reg fetched) =
      Z_to_bv 1 1).
    change (ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa) in Hmisa.
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hfetched)).
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hhart)) in Hmisa.
    change (Sail._get_Misa_C (csr_misa (hart_csr h)) = Z_to_bv 1 1).
    rewrite Hmisa. apply bv_eq. reflexivity. }
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hhart HS (scalar_exact_boundary_devices _ _ _ _ Hboundary)
    (scalar_exact_boundary_software_mip _ _ _ _ Hboundary))
    as (t_update & Hupdate & _ & Hmip & Hmask).
  destruct (scalar_exact_board_reachable_observed_sync_trap_fetch_matches
    initial_ram disk sectors sys h s step_no waiting final final_mem trace cause trap_address
    Hinvariant Hmacro Hobserve)
    as (Hwait & observed & executed & t_irq & t_dispatch & t_active & txns & source &
      result_fetch & source_tlb & actual_fetched & actual_t_fetch & _ & Hirq_active &
      Hdispatch & Hactive & _ & Houtcome & _ & _).
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & Hepc & Hsd & Hgva & Hvec & Hpmm).
  assert (Hreenter : sail_run handle
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  assert (Hentry_frame : scalar_fetch_data_reg_frame sampled entry).
  { eapply scalar_fetch_data_reg_frame_trans with (s' := fetched).
    - intros r Htlb _. exact (Hfetch_frame r Htlb).
    - apply scalar_fetch_data_reg_frame_nextpc. }
  pose proof (scalar_board_controls_from_sampled_data_frame s entry Hentry_frame)
    as Hentry_controls_frame.
  assert (Hentry_controls : scalar_exact_board_sv39_controls 0x80000000 entry).
  { eapply scalar_exact_board_sv39_controls_frame.
    2: exact (scalar_exact_boundary_controls _ _ _ _ Hboundary).
    intros r Hin. apply Hentry_controls_frame.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto. }
  assert (Hpmm_eff : scalar_pmm_disabled s eff).
  { apply Hpmm. intro Hmachine. rewrite Hmachine in Hpaged. discriminate. }
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_controls_frame
    Hpmm_eff) as Hentry_pmm.
  destruct (Hdecode HC) as (Hdecode_source & Hdecode_run & Hredirect).
  pose proof Hraw_fetch as Hsource_fetch. rewrite Hdecode_source in Hsource_fetch.
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _ Hsource_fetch Hfetch_bus)
    as Hfetch_safe.
  destruct (scalar_exact_board_compressed_data_entry h fetched tlb1 ic1 Hfetched Hfetch_cache)
    as (Hentry & Hentry_cache & _ & Hlanding).
  destruct (sail_run_hart_active_matched_rvc_redirect_execution_inversion board step_no
    sampled mem fetched half instruction redirected false t_dispatch [] t_fetch observed executed
    t_active HC Hdecode_run Hredirect Hdispatch Hreenter Hsail_fetch Hlanding Hactive)
    as (result & t_exec & Hexec & Hobs).
  assert (Hbody : sail_run handle
    (Sail.execute_LOAD imm (ST.Regidx rs) (ST.Regidx rd) false (width_bytes_Z w))
    (entry, mem) result executed t_exec) by exact Hexec.
  rewrite Hobs in Hactive, Houtcome.
  destruct (sail_execute_load_run_inversion handle imm (ST.Regidx rs) (ST.Regidx rd)
    false w (entry, mem) result executed t_exec Hbody)
    as (read_state & [payload|outer] & t_read & Hread & Hend).
  { destruct Hend as (_ & _ & Hsuccess & _).
    rewrite Hsuccess, (R_hart_active _ _ Hhart Hwait) in Houtcome. discriminate. }
  destruct Hend as (Hresult & Hresult_state & Hresult_trace).
  subst result.
  rewrite <- Hresult_state, <- Hresult_trace in Hread.
  clear Hresult_state Hresult_trace.
  pose proof (scalar_virtual_ranges_aligned va w (translation_active cs eff) Haligned) as Hranges.
  destruct (scalar_exact_board_singleton_load_virtual_fault_fragment h_read entry rom ram rs imm w
    outer executed t_exec Hentry Hpaging Hsatp Hstatus Hentry_pmm Hranges Hread)
    as (inner & t_info & t_addr & t_pre & t_page & t_fragment & Hfragment & Hoffset & _).
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  set (h_data := set_tlb h_read tlb_data).
  pose proof (scalar_paging_registers_from_hart h_read entry eff Hentry Hpaging Hsatp)
    as Hdata_paging.
  destruct Hentry_controls as [Hentry_pma Hentry_htif Hentry_ukte Hentry_sse Hentry_pbmt].
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h_read entry rom ram
    AccLoad va walk pa tlb_data Hentry Hentry_cache Hdata_paging Sv39PermLoad
    (fun _ => Hentry_ukte) Hentry_sse Hentry_pbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va entry ram
      (scalar_exact_board_pte_pma_regions 0x80000000 0 entry Hsize Hentry_pma)
      (R_hart_pmp _ _ Hentry) Hlegal Hentry_htif) Hsource_data Hwalk)
    as (translated & t_translate & Htranslated & Hproject & Hdata & Hdata_cache & Hdata_frame).
  change (R_hart h_data translated) in Hdata.
  assert (Hpa_aligned : is_aligned pa w = true).
  { exact (translate_addr_direct_success_preserves_alignment cfg cs tlb1 priv AccLoad
      va walk pa tlb_data w Hsource_data Haligned). }
  assert (Hdata_pma : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Hdata_frame by discriminate. exact Hentry_pma. }
  assert (Hdata_htif : ST.register_lookup
    (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None).
  { rewrite Hdata_frame by discriminate. exact Hentry_htif. }
  assert (Hlen : (1 <= width_bytes w <= 8)%nat) by (destruct w; cbv [width_bytes]; lia).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff translated
    (scalar_paging_registers_from_hart h_data translated eff Hdata Hpaging Hsatp)) as [t_post Hpage].
  rewrite Hpaged in Hpage.
  assert (Hgva_ai : Sail.access_is_gva ai = false).
  { unfold ai, Sail.access_is_gva. destruct eff; reflexivity. }
  destruct (scalar_exact_board_paged_read_protection_error_reflects 0x80000000
    cs priv tlb1 tlb_data entry translated rom ram va pa (width_bytes w) [] ai walk
    t_translate t_post inner executed t_fragment Hsize Hlen Hdata_pma Hdata_htif
    eq_refl Hgva_ai (R_hart_pmp _ _ Hdata) Hlegal Hroute
    Hsource_data Hwalk Htranslated Hpage Hfragment)
    as (fault_txns & target & _ & _ & Hinner & Hexecuted & Hprotection).
  assert (Hclass : target = va /\
    (pmp_check (csr_pmp cs) eff pa w AccLoad = false \/
      pma_check_access cfg pa w AccLoad false false = None)).
  { destruct Hprotection as [(Hpma_denied & Htarget & _) | (fault & reads & Hfirst & Htarget & _)].
    - exact (conj Htarget (or_intror Hpma_denied)).
    - change (scalar_first_denied
        (scalar_physical_checks cs eff AccLoad pa (width_bytes w) pma_ram_attrs) = Some fault) in Hfirst.
      rewrite (ScalarAccessAlignedRange.scalar_aligned_checks_are_single cs eff AccLoad pa
        w pma_ram_attrs Hpa_aligned) in Hfirst.
      assert (Hdenied : pmp_check (csr_pmp cs) eff pa w AccLoad = false).
      { destruct (pmp_check (csr_pmp cs) eff pa w AccLoad); [discriminate Hfirst | reflexivity]. }
      rewrite Hdenied in Hfirst. injection Hfirst as <-.
      unfold scalar_fault_address in Htarget. rewrite Z.sub_diag, bv_add_Z_0 in Htarget.
      exact (conj Htarget (or_introl Hdenied)). }
  destruct Hclass as [Htarget Hdenial].
  subst target.
  set (ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) va).
  subst executed.
  destruct (scalar_split_load_reported_trap
    (ST.register_lookup sail_priv_reg translated) ctx (sail_pc translated) va)
    as (reported & Hreported & Hreported_label).
  rewrite Hinner in Hoffset.
  change (outer = Sail.with_excinst_offset
    (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated))
      (ST.Virtaddr va)) in Hoffset.
  pose proof (eq_trans Hoffset Hreported) as Houter.
  rewrite Houter in Hactive, Houtcome.
  assert (Hlabel : HTrap false cause trap_address =
    HTrap false (exception_code ExcLoadAccessFault) va).
  { change (Some (sail_exception_outcome reported) = Some (HTrap false cause trap_address))
      in Houtcome.
    rewrite Hreported_label in Houtcome. unfold ctx in Houtcome.
    rewrite (scalar_address_exception_outcome ExcLoadAccessFault (ST.E_Load_Access_Fault tt)
      va ltac:(constructor)) in Houtcome. now inversion Houtcome. }
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s step_no waiting
    final final_mem trace cause trap_address Hboundary Hwait Hmacro Hobserve) as Hnone.
  assert (Hload : load_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) tlb1
    va w walk (LoadFault ExcLoadAccessFault va tlb_data)).
  { unfold load_scalar_using. rewrite Haligned, Bool.andb_false_r.
    rewrite split_access_chunks_aligned by
      exact (ScalarAccessTranslatedAlignment.scalar_is_aligned_remainder _ _ Haligned).
    apply LoadChunks_Fault. eapply LoadChunk_PmpPmaFault; eassumption. }
  assert (Hbus : bus_txns_step bus (fetch_txns ++ walk) ram ram).
  { exact (bus_txns_step_append bus fetch_txns walk ram ram ram Hfetch_bus Hwalk). }
  set (htrap := apply_trap h_data false (exception_code ExcLoadAccessFault) va).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram)).
  pose proof (scalar_source_load_fault_macro_at_length cfg translate_addr_direct irqs mtime h ram ram bus
    w imm true rs rd 2 (zext32 half) tlb1 ic1 tlb_data fetch_txns walk ExcLoadAccessFault va
    (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) Hwait Hnone Hsource_fetch Hload Hbus) as Hsource.
  pose proof (scalar_direct_success_translation_load_store_trace cfg cs tlb1 priv AccLoad va walk
    pa tlb_data Hsource_data) as Hwalk_safe.
  assert (Hschedule : clos_refl_trans SysState
    (fun before after => sys_step board before EvSilent after) sys sys_final).
  { eapply (scalar_sail_board_source_macro_realizes_sys_steps 0x80000000)
      with (observation := mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) va)
        (fetch_txns ++ walk)); [..|exact Hsource].
    - apply scalar_sail_board_ram_trace_routes.
    - exact (scalar_exact_boundary_single_hart _ _ _ _ Hboundary).
    - exact (scalar_exact_boundary_hart0 _ _ _ _ Hboundary).
    - eapply scalar_hart_ram_macro_trace_routable; [apply Forall_app; now split | exact Hsource]. }
  assert (Hdata_entry_frame : scalar_fetch_data_reg_frame sampled translated).
  { eapply scalar_fetch_data_reg_frame_trans; [exact Hentry_frame |].
    intros r Htlb _. exact (Hdata_frame r Htlb). }
  pose proof (scalar_board_controls_from_sampled_data_frame s translated Hdata_entry_frame)
    as Htranslated_controls.
  pose proof (scalar_board_sampled_data_register_frame s translated Hdata_entry_frame) as Hframe.
  assert (Hbody_devices : R_sail_board_devices sys translated).
  { pose proof (scalar_exact_boundary_devices _ _ _ _ Hboundary) as [[Hmsip Hcmp Htime] Hsignals].
    constructor.
    - constructor; rewrite (Hframe _) by (reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. now rewrite !(Hframe _) by (reflexivity || discriminate). }
  assert (Hbody_mip : scalar_mip_software_frame (hart_csr h_data) translated).
  { apply (scalar_software_mip_frame_congr cs _ s_irq translated); [reflexivity|reflexivity| |].
    - unfold sail_mip_raw, SailIrqUpdate.r_mip.
      rewrite Hdata_entry_frame by discriminate.
      unfold sampled.
      now rewrite sample_retirement_lookup_other by reflexivity.
    - exact (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask). }
  assert (Hbody_res : R_sail_reservation (hart_reservation h_data) translated).
  { pose proof (scalar_exact_boundary_reservation _ _ _ _ Hboundary) as Hreserve.
    unfold R_sail_reservation in Hreserve |- *.
    rewrite (Hframe sail_reservation_addr_reg) by (reflexivity || discriminate).
    exact Hreserve. }
  assert (Hbody_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0).
  { rewrite (Hframe (ST.R_bitvector_64 ST.mhartid)) by (reflexivity || discriminate).
    exact (scalar_exact_boundary_mhartid _ _ _ _ Hboundary). }
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa translated))
    (MachineWord.N_to_word 1 1) = true).
  { unfold sail_r_misa in *. rewrite Hframe by (reflexivity || discriminate). exact HS. }
  destruct (scalar_exact_board_ordinary_trap_finalize_with_excinst_offset_with_controls
    0x80000000 sys h h_data s s_irq translated step_no ExcLoadAccessFault (ST.E_Load_Access_Fault tt) va (ST.Virtaddr va) reported info
    t_update t_active Hboundary Hbody_mhartid ltac:(constructor) Hdata Hwait Hbody_devices Hbody_mip Hdata_cache
    Htranslated_controls Hbody_res HS_body Hepc Hsd (fun _ => Hgva) (Hvec (exception_code ExcLoadAccessFault))
    Hupdate Hirq_active (eq_sym Hreported) Hactive Hschedule)
    as (expected & expected_trace & Hcanonical & _ & Hclock & Hexact & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hmacro Hcanonical)
    as (Hwaiting & Hend & Hmemory & Htrace).
  subst expected expected_trace.
  assert (Htlb : hart_tlb htrap = tlb_data /\ hart_icache htrap = ic1).
  { unfold htrap, apply_trap, take_trap. cbn beta zeta.
    destruct (negb _ && _)%bool; split; reflexivity. }
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram
    fetch_txns 2 (zext32 half) (decode16 half) tlb1 ic1 ram
    Hsize Hcoherent Hraw_fetch Hfetch_bus)) as Hcoherent_fetch.
  exists translated, reported, t_translate, t_active.
  refine (conj Hlabel (conj Hsource_fetch (conj Htranslated (conj Hproject
    (conj Hactive (conj Hload (conj Hdenial _))))))).
  destruct Htlb as [Htlb Hic].
  refine (conj Htlb (conj Hic (conj Hsource (conj Hwaiting (conj Hmemory (conj Hclock _)))))).
  split; [|exact Hcontrols].
  split.
  - eapply rt_trans; [exact Hreach|].
    destruct Hclock as [[Hschedule' _ _] _].
    exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule').
  - split; [|exact Hexact].
    change (icache_byte_matches_ram ram (hart_icache htrap)). now rewrite Hic.
Qed.
