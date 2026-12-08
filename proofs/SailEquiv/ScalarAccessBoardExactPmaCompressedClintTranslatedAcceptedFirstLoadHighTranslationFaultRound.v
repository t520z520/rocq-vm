(** * Matched-fetch traps for accepted-first translated compressed CLINT loads *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps Decode PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
  HartStateEquiv MachineRegisterEquiv RamChunks StoreBuffer MemComposition IrqEquivTimerProfile
  IrqEquivUpdateFull SailIrqUpdate IrqEquivSourceMipBridge PmpEquiv Sv39EquivPmpScan Sv39EquivWalkBody
  ScalarAccessBoardBoundary ScalarAccessBoardFetchReplay ScalarAccessBoardSourceTranslationFault ScalarAccessFetchDataFrame ScalarAccessCounterGates JumpAlignment
  ScalarAccessBoardScalarSetup ScalarAccessBoardSourceWalk ScalarAccessSetupPmm ScalarAccessPaging
  ScalarAccessPointerMask ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation ScalarAccessSv39PageFault ScalarAccessAlignedVirtualLoad
  ScalarAccessAlignedLoadFrameMacro ScalarAccessVirtualTranslationFault ScalarAccessBoardLrScMisaligned
  ScalarAccessTrapHandler ScalarAccessOrdinaryTrapHandler ScalarAccessActiveLoad
  ScalarAccessRoutedTrapMacro ScalarAccessLoadTrapMacro ScalarAccessSampledNoIrq
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile ScalarAccessUpdateMip SailBoardInputs
  ScalarAccessBoardClockProfile ScalarAccessBoardClockMisaProfile ScalarAccessBoardMisaProfile
  ScalarAccessBoardCachePostlude ScalarAccessDirectTranslationCache
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  FenceEquiv PrivEquiv_MretSretMacro LrScEquiv WfiBoundary
  ScalarAccessBoardReservationProfile ScalarAccessBoardClockSchedule ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardPostlude SigEquiv ScalarAccessBoardSoftwareMip ScalarAccessBoardOrdinaryTrapFinalize
  ScalarAccessAlignedLoadPmpRun ScalarAccessAlignedPmpDenial
  ScalarAccessTranslatedAlignment ScalarAccessSourceTranslation ScalarAccessFaultAddress
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaRam ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaVirtualFault ScalarAccessBoardExactPmaAddresses
  ScalarAccessDataPmaAccess
  ScalarAccessOrdinaryTrapState ScalarAccessOrdinaryTrapBoardFrame
  ScalarAccessBoardAmoMisaligned ScalarAccessRetiredMacro ScalarAccessTrappedMacro ScalarAccessMacroObservation
  ScalarAccessSupervisorTrap EcallEbreakEquiv EcallEbreakEquiv_TrapDispatch IrqEquivTrapBoundary.


From RocqVMProofs.SailEquiv Require Import ClintEquiv_Profile IrqEquivActive ScalarAccessBoardClintMacroSchedule
  ScalarAccessBoardExactPmaTrapExcinstOffsetFinalize ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighTranslationFaultFromWalk ScalarAccessBoardSourceTranslationFault ScalarAccessBoardExactPmaClintTranslatedSplitLoadProjection BoardMmioTrace ScalarAccessSv39PageFault Sv39EquivWalkBody ScalarAccessOrdinaryTrapHandler ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessActiveRvc ScalarAccessRvcOrdinaryLoadDecode ScalarAccessExecuteLoad
  ScalarAccessBoardExactPmaCompressedLoadReflect ScalarAccessBoardExactPmaLoadBoardFinishLength.
Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_clint_walk_control_register_in_board r :
  In r scalar_exact_board_sv39_control_registers ->
  In r scalar_board_control_registers.
Proof.
  cbn [scalar_exact_board_sv39_control_registers scalar_board_control_registers In].
  intros [<- | [<- | [<- | [<- | []]]]].
  - now left.
  - now right; left.
  - now right; right; right; right; right; right; left.
  - now right; right; right; right; right; left.
Qed.

Theorem scalar_exact_board_compressed_clint_translated_accepted_first_load_high_translation_fault_from_fetch `{FloatOps}
    sys h s step_no (half : word16) tlb ic pa_low tlb_mid fetch_bus
    walk_low walk_high fetched t_fetch second exc :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let bus := bus_route_step board (MasterHart 0) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let encoding := rvc_ordinary_load_encoding half in
  let instruction := rvc_load_instruction encoding in
  let w := rvc_load_width encoding in
  let rs := rvc_load_base encoding in
  let rd := rvc_load_destination encoding in
  let imm := rvc_load_offset encoding in
  let redirected := ST.LOAD (imm, ST.Regidx rs, ST.Regidx rd, false, width_bytes_Z w) in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let raw := zext32 half in
  let fault_va := fst second in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_data := set_icache (set_tlb h tlb_mid) ic in
  let htrap := apply_trap h_data false code fault_va in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  rvc_ordinary_load_bits half ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  Forall scalar_ram_load_store_success fetch_bus ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_bus (FetchOk 2 raw (decode16 half) tlb ic) (ST.F_RVC half) tlb fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  w = W8 ->
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) ->
  scalar_uniform_width pa_low 4%nat = W4 ->
  scalar_clint_window pa_low 4 ->
  ~ scalar_clint_native_register_rejected pa_low W4 ->
  pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true ->
  translate_addr_direct cfg cs tlb_mid priv AccLoad fault_va walk_high (TransFault exc) ->
  bus_txns_step ram_bus walk_low ram ram ->
  bus_txns_step ram_bus walk_high ram ram ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists final trace v,
    let served := (BusLoad pa_low W4 RData, BusOk v) in
    let data_trace := walk_low ++ served :: walk_high in
    board_mmio_trace board (fetch_bus ++ data_trace) = [served] /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
      (mkHartMacroObservation (HTrap false code fault_va) (fetch_bus ++ data_trace)) htrap sys /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code fault_va) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram handle mem ram_bus bus cs priv eff encoding instruction w rs rd imm redirected va raw fault_va code delegated vec h_read h_data htrap sys_final
    Hform Hboundary Hwait Hnone Hfetch_ok Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm
    Hwidth Hmis Hactive_page Hplan Hsrc_low Hwidth_low Hwindow_low Haccept Hallow_low
    Hsrc_high Hwalk_low Hwalk_high Hepc Hsd Hmachine Hvec.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hrel.
  pose proof (scalar_exact_boundary_devices _ _ _ _ Hboundary) as Hdev.
  pose proof (scalar_exact_boundary_software_mip _ _ _ _ Hboundary) as Hsoftware.
  pose proof (scalar_exact_boundary_controls _ _ _ _ Hboundary) as Hcontrols.
  pose proof (scalar_exact_boundary_reservation _ _ _ _ Hboundary) as Hreservation.
  pose proof (scalar_exact_boundary_mhartid _ _ _ _ Hboundary) as Hmhartid.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa_reg.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true).
  { rewrite Hmisa_reg. reflexivity. }
  set (s_irq := sail_mip_before_callback s).
  set (sample := sample_retirement_state s_irq).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (t_irq & Hirq & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq))
    (MachineWord.N_to_word 1 1) = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime Hirq_rel HS_irq Hmip Hmask Hnone)
    as (t_dispatch & Hdispatch).
  destruct Hreplay as (Hsource_fetch & Hfetch_bus & _ & Hsail_fetch & Hfetched & Hfetched_cache & Hfetch_frame).

  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2)).
  destruct (scalar_fetch_data_hart_frame_at 2 h s_irq fetched body tlb ic Hirq_rel Hfetch_frame
    ltac:(intros; reflexivity)) as (_ & Hlanding & Hbody & _ & Hentry_frame).
  assert (Hbody_cache : R_scalar_direct_translation_cache tlb body).
  { apply (scalar_direct_cache_lookup_frame tlb fetched); [|exact Hfetched_cache].
    unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  pose proof (scalar_board_sampled_data_register_frame s body Hentry_frame) as Hbody_lookup.
  pose proof (scalar_board_controls_from_sampled_data_frame s body Hentry_frame) as Hbody_frame.
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body))
    (MachineWord.N_to_word 1 1) = true).
  { change (@eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) body))
      (MachineWord.N_to_word 1 1) = true).
    rewrite Hbody_lookup by (reflexivity || discriminate). exact HS. }
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by (split; [reflexivity | apply Z.le_refl]).
  pose proof (scalar_paging_registers_from_hart h_read body eff Hbody Hpaging Hsatp) as Hbody_paging.
  assert (Hbody_controls : scalar_exact_board_sv39_controls 0x80000000 body).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. exact (Hbody_frame r (scalar_clint_walk_control_register_in_board r Hin)). }
  destruct Hbody_controls as [Hbody_pma Hbody_htif Hbody_ukte Hbody_sse Hbody_pbmt].
  assert (Hbody_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0).
  { rewrite Hbody_lookup by (reflexivity || discriminate). exact Hmhartid. }
  assert (Hbody_clint : R_clint_hart_zero (sys_clint sys) body).
  { destruct Hdev as [[Hmsip Hcmp Htime] _].
    constructor; rewrite Hbody_lookup by (reflexivity || discriminate); assumption. }
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  pose proof (scalar_exact_board_data_walk_routes cs priv tlb tlb_mid va pa_low AccLoad walk_low
    sys Hsingle Hsrc_low Hwalk_low) as Hroute_low.
  pose proof (scalar_sail_board_fault_translation_trace_success 0x80000000 0 cs tlb_mid
    priv AccLoad fault_va walk_high exc ram Hsize Hsrc_high Hwalk_high) as Hhigh_success.
  pose proof (scalar_successful_ram_transactions_routable board walk_high ram ram
    Hhigh_success Hwalk_high) as Hhigh_requests.
  pose proof (scalar_sail_board_ram_trace_routes 0x80000000 walk_high sys ram
    Hsingle Hhigh_requests Hwalk_high) as Hroute_high.
  replace (scalar_source_board_ram sys ram) with sys in Hroute_high
    by (unfold ram; destruct sys; reflexivity).
  destruct (scalar_exact_board_clint_translated_first_load_high_translation_fault_from_walks
    h_read sys body va pa_low second walk_low walk_high tlb_mid exc
    Hmis Hactive_page Hplan Hsrc_low Hwidth_low Hwindow_low Haccept Hallow_low
    Hsrc_high Hwalk_low Hwalk_high Hroute_low Hroute_high
    Hbody Hbody_cache Hpaging Hsatp Hbody_mhartid Hbody_clint Hbody_pma Hbody_htif
    (fun _ => Hbody_ukte) Hbody_sse Hbody_pbmt Hlegal)
    as (translated & t_low & t_high & tread & v & context & fault & _ & _ & _ & _ &
        Hvirtual & Hload & Hdata_bus & Htranslated & Hdata_cache & Htranslate_frame &
        Hbits & Haddr & _ & Hfault & tag & Hctx).
  assert (Hwalk_bits : Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
    Z_to_bv 6 (exception_code (sv39_walk_exception AccLoad fault))).
  { rewrite Hfault. exact Hbits. }
  destruct (scalar_sv39_fault_context_outcome true fault context fault_va Hwalk_bits Haddr)
    as [Htag _].
  rewrite Hctx in Htag.
  change (tag = scalar_fault_type true (scalar_sv39_is_page_fault fault)) in Htag.
  set (exception := scalar_fault_type true (scalar_sv39_is_page_fault fault)).
  assert (Hkind : scalar_address_exception exc exception).
  { rewrite <- Hfault. unfold exception. destruct fault; constructor. }
  rewrite Hctx, Htag in Hvirtual.
  fold exception in Hvirtual.
  change (R_hart h_data translated) in Htranslated.
  assert (Htranslated_sample : scalar_fetch_data_reg_frame sample translated).
  { eapply scalar_fetch_data_reg_frame_trans; [exact Hentry_frame|].
    intros r Htlb _. exact (Htranslate_frame r Htlb). }
  pose proof (scalar_board_sampled_data_register_frame s translated Htranslated_sample) as Htranslated_lookup.
  pose proof (scalar_board_controls_from_sampled_data_frame s translated Htranslated_sample) as Htranslated_frame.
  assert (Htranslated_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0).
  { rewrite Htranslated_lookup by (reflexivity || discriminate). exact Hmhartid. }
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
               ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  set (ctx := scalar_address_exception_context exception fault_va).
  set (served := (BusLoad pa_low W4 RData, BusOk v) : BusTxn).
  set (data_trace := walk_low ++ served :: walk_high).
  destruct (sail_scalar_access_setup_from_pmm_profile board h_read body mem false w rs imm
    Hbody Hstatus Hbody_paging HS_body (scalar_board_controls_frame_pmm s body eff Hbody_frame Hpmm))
    as (ti & ta & tpage & Hinfo & Haddress & Hpage).
  assert (Hvirtual_width : sail_run handle
    (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
    (body, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)))
    (translated, mem) tread).
  { rewrite Hwidth. exact Hvirtual. }
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sample)) (sample, mem) false (sample, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  assert (HC : sail_misa_c_enabled fetched).
  { change (Sail._get_Misa_C (ST.register_lookup SailPostlude.sail_misa_reg fetched) =
      Z_to_bv 1 1).
    change (ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa) in Hmisa_reg.
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hfetched)).
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hrel)) in Hmisa_reg.
    change (Sail._get_Misa_C (csr_misa (hart_csr h)) = Z_to_bv 1 1).
    rewrite Hmisa_reg. apply bv_eq. reflexivity. }
  destruct (rvc_ordinary_load_decode_execute_agrees reject_effects fetched half Hform HC)
    as (Hdecode & Hdecode_run & Hredirect).
  destruct (sail_execute_load_trap_from_virtual handle ltac:(intros T e [regs physical]; reflexivity)
    imm (ST.Regidx rs) (ST.Regidx rd) false w _ (ST.Virtaddr va)
    (ST.register_lookup sail_priv_reg translated) ctx (sail_pc translated) (body, mem) (body, mem)
    (translated, mem) ti ta tread Hinfo Haddress Hvirtual_width)
    as (reported & Hexec & _ & Hoffset).
  assert (Hexecute : sail_run handle (Sail.execute redirected) (body, mem)
    (ST.Trap (ST.register_lookup sail_priv_reg translated, reported, sail_pc translated)) (translated, mem)
    (ti ++ ta ++ tread)).
  { exact Hexec. }
  destruct (sail_scalar_run_hart_active_rvc_redirect board mem sample fetched step_no half instruction
    redirected _ translated false t_dispatch [] t_fetch _ HC Hdecode_run Hredirect Hdispatch
    Hreenter Hsail_fetch Hlanding Hexecute) as (tbody & Hactive).
  rewrite Hdecode in Hsource_fetch.
  change (fetch_instr_direct cfg h fetch_bus
    (FetchOk 2 raw (Some (I_Load w true rd rs (sext64 imm))) tlb ic)) in Hsource_fetch.
  assert (Hfetch_requests : scalar_ram_macro_requests board fetch_bus)
    by (eapply scalar_successful_ram_transactions_routable; eassumption).
  pose proof (scalar_sail_board_ram_trace_routes 0x80000000 fetch_bus sys ram
    (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) Hfetch_requests Hfetch_bus) as Hfetch_route.
  replace (scalar_source_board_ram sys ram) with sys in Hfetch_route
    by (unfold ram; destruct sys; reflexivity).
  assert (Hfetch_range : Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) fetch_bus).
  { eapply Forall_impl; [|exact Hfetch_requests]. intros txn Hreq. exact (proj1 Hreq). }
  pose proof (sail_board_ram_traffic_projects_empty 0x80000000 fetch_bus Hfetch_range) as Hfetch_mmio.
  pose proof (scalar_exact_board_data_walk_projects_no_mmio cs priv tlb tlb_mid va pa_low
    AccLoad walk_low ram Hsrc_low Hwalk_low) as Hwalk_low_mmio.
  pose proof (scalar_exact_board_failed_load_walk_projects_no_mmio cs priv tlb_mid fault_va
    walk_high exc ram Hsrc_high Hwalk_high) as Hwalk_high_mmio.
  assert (Hprojection : board_mmio_trace board (fetch_bus ++ data_trace) = [served]).
  { unfold data_trace. rewrite <- (app_nil_r walk_high) at 1.
    exact (scalar_exact_board_clint_split_read_projection fetch_bus walk_low walk_high []
      pa_low v Hfetch_mmio Hwalk_low_mmio Hwalk_high_mmio Hwindow_low). }
  assert (Hbus : bus_txns_step bus (fetch_bus ++ data_trace) sys sys).
  { eapply bus_txns_step_append; [exact Hfetch_route|exact Hdata_bus]. }
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) as Hempty.
  assert (Hload_full : load_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h)
    tlb va w data_trace (LoadFault exc fault_va tlb_mid)).
  { rewrite Hempty, Hwidth. exact Hload. }
  assert (Htrap_empty : hart_sbuf htrap = []).
  { unfold htrap. rewrite hart_sbuf_apply_trap. exact Hempty. }
  assert (Hboard : board_hart_step board 0%nat sys h (HBus (fetch_bus ++ data_trace)) htrap).
  { change (hart_step_direct cfg irqs mtime h (HBus (fetch_bus ++ data_trace)) htrap).
    exact (@StepUsing_LoadFault H translate_addr_direct HartEvent (fun _ ev => ev) cfg irqs mtime h
      fetch_bus data_trace 2 raw tlb ic w true rd rs (sext64 imm) exc fault_va tlb_mid
      Hwait Hnone Hsource_fetch Hload_full). }
  assert (Hsource_raw : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
    (mkHartMacroObservation (HTrap false code fault_va) (fetch_bus ++ data_trace)) htrap sys).
  { pose proof (IrqEquivActive.set_sbuf_nil_of_empty htrap Htrap_empty) as Htrap'.
    rewrite <- Htrap' at 1.
    replace (fetch_bus ++ data_trace) with ((fetch_bus ++ data_trace) ++ map drain_txn (hart_sbuf htrap)) at 1
      by now rewrite Htrap_empty, app_nil_r.
    eapply LabeledMacro with (event := HBus (fetch_bus ++ data_trace)) (h1 := htrap) (b1 := sys).
    - exact Hempty.
    - apply LabeledBoundaryBus.
        exact (@StepUsing_LoadFault H translate_addr_direct (HartOutcome * HartEvent)
        SeqMacroOutcome.observe_event cfg irqs mtime h fetch_bus data_trace 2 raw tlb ic w true rd rs
        (sext64 imm) exc fault_va tlb_mid Hwait Hnone Hsource_fetch Hload_full).
    - exact Hbus.
    - rewrite Htrap_empty. constructor. }
  pose proof (scalar_sail_board_clint_load_macro_schedule 0x80000000 sys h htrap (fetch_bus ++ data_trace)
    (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) Htrap_empty Hboard Hbus) as Hschedule.
  assert (Hbody_devices : R_sail_board_devices sys translated).
  { destruct Hdev as [[Hmsip Hcmp Htime] Hsignals].
    constructor.
    - constructor; rewrite (Htranslated_lookup _) by (reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. now rewrite !(Htranslated_lookup _) by (reflexivity || discriminate). }
  assert (Hbody_mip : scalar_mip_software_frame (hart_csr h_data) translated).
  { apply (scalar_software_mip_frame_congr cs _ s_irq translated); [reflexivity|reflexivity| |].
    - unfold sail_mip_raw. rewrite Htranslate_frame by discriminate.
      unfold body, put_sail_nextpc.
      rewrite register_lookup_set_other by reflexivity.
      rewrite Hfetch_frame by discriminate.
      unfold sample.
      now rewrite sample_retirement_lookup_other by reflexivity.
    - exact (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask). }
  assert (Hbody_res : R_sail_reservation (hart_reservation h_data) translated).
  { unfold R_sail_reservation in *.
    change (ST.register_lookup sail_reservation_addr_reg translated = hart_reservation h).
    rewrite (Htranslated_lookup sail_reservation_addr_reg) by (reflexivity || discriminate).
    exact Hreservation. }
  assert (HS_translated : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa translated))
    (MachineWord.N_to_word 1 1) = true).
  { change (@eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) translated))
      (MachineWord.N_to_word 1 1) = true).
    now rewrite Htranslate_frame by discriminate. }
  destruct (scalar_exact_board_ordinary_trap_finalize_with_excinst_offset_with_controls
    0x80000000 sys h h_data s s_irq translated step_no exc exception
    fault_va (ST.Virtaddr va) reported _ t_irq tbody Hboundary Htranslated_mhartid
    Hkind Htranslated Hwait Hbody_devices Hbody_mip Hdata_cache Htranslated_frame Hbody_res HS_translated
    Hepc Hsd Hmachine Hvec Hirq (R_hart_active h s_irq Hirq_rel Hwait) Hoffset Hactive Hschedule)
    as (final & trace & Hsail & Hretired & Hround & Hfinal & Hfinal_controls).
  exists final, trace, v. exact (conj Hprojection
    (conj Hsource_raw (conj Hsail (conj Hretired (conj Hround (conj Hfinal Hfinal_controls)))))).
Qed.

