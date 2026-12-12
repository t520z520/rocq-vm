(** * Matched-fetch actual store trap crossing the exact lower SIG edge *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps Decode PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
  HartStateEquiv MachineRegisterEquiv RamChunks MemComposition IrqEquivTimerProfile
  IrqEquivUpdateFull SailIrqUpdate IrqEquivSourceMipBridge PmpEquiv Sv39EquivPmpScan Sv39EquivWalkBody
  ScalarAccessBoardBoundary ScalarAccessBoardFetchReplay ScalarAccessBoardSourceTranslationFault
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
  ScalarAccessBoardPostlude ScalarAccessBoardSoftwareMip ScalarAccessBoardOrdinaryTrapFinalize
  ScalarAccessAlignedLoadPmpRun ScalarAccessAlignedPmpDenial
  ScalarAccessTranslatedAlignment ScalarAccessSourceTranslation ScalarAccessFaultAddress
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaRam ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslationReflect BoardMmioTrace
  ScalarAccessOrdinaryTrapState ScalarAccessOrdinaryTrapBoardFrame
  ScalarAccessBoardAmoMisaligned ScalarAccessRetiredMacro ScalarAccessTrappedMacro ScalarAccessMacroObservation
  ScalarAccessSupervisorTrap EcallEbreakEquiv EcallEbreakEquiv_TrapDispatch IrqEquivTrapBoundary
  StoreBuffer ScalarAccessExecuteStore ScalarAccessActiveStore ScalarAccessStoreTrapMacro
  ScalarAccessAlignedStorePmpRun ScalarAccessStoreMacro
  ScalarAccessBoardExactPmaAlignedLoadPmpTrap ScalarAccessBoardExactPmaVirtualFault
  ScalarAccessDataPmaAccess ScalarAccessBoardExactPmaTrapExcinstOffsetFinalize.

From RocqVMProofs.SailEquiv Require Import IrqEquivActive ScalarAccessBoardClintMacroSchedule
  ScalarAccessBoardExactPmaTranslatedSigLowerEdgeStorePmaFaultFromWalk.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_translated_sig_lower_edge_store_fault_from_fetch `{FloatOps}
    sys h s step_no w (imm : bv 12) (rs1 rs2 : reg_id)
    tlb ic tlb_data fetch_bus walk fetched t_fetch pa :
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
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let raw := encode_store w imm rs1 rs2 in
  let exc := ExcStoreAccessFault in
  let data_trace := walk in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_data := set_icache (set_tlb h tlb_data) ic in
  let htrap := apply_trap h_data false code va in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  Forall scalar_ram_load_store_success fetch_bus ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  bv_unsigned pa < 0x0C000000 < bv_unsigned pa + width_bytes_Z w ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) ->
  bus_txns_step ram_bus walk ram ram ->
  translation_active cs eff = true ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
      (mkHartMacroObservation (HTrap false code va) (fetch_bus ++ data_trace)) htrap sys /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code va) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    scalar_board_controls_preserved s final /\
    board_mmio_trace board data_trace = [] /\
    board_mmio_trace board (fetch_bus ++ data_trace) = [] /\
    forall actual_wait actual_final actual_mem actual_trace,
      sail_macro_step handle step_no false (fun _ => true) s mem
        actual_wait actual_final actual_mem actual_trace ->
      actual_wait = false /\ actual_final = final /\
      actual_mem = mem /\ actual_trace = trace.
Proof.
  intros board cfg irqs mtime rom ram handle mem ram_bus bus cs priv eff va raw exc data_trace code delegated vec h_read h_data htrap sys_final
    Hboundary Hwait Hnone Hfetch_ok Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm
    Hedge Hsource_data Hwalk Hactive_data Hepc Hsd Hmachine Hvec.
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
  unfold raw in Hsource_fetch. rewrite vm_decode_store in Hsource_fetch.
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  destruct (scalar_fetch_data_hart_frame h s_irq fetched body tlb ic Hirq_rel Hfetch_frame
    ltac:(intros; reflexivity)) as (_ & Hlanding & Hbody & _ & _).
  assert (Hbody_cache : R_scalar_direct_translation_cache tlb body).
  { apply (scalar_direct_cache_lookup_frame tlb fetched); [|exact Hfetched_cache].
    unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  pose proof (scalar_board_controls_through_translation s fetched body Hfetch_frame
    ltac:(reflexivity)) as Hbody_frame.
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body))
    (MachineWord.N_to_word 1 1) = true).
  { change (@eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) body))
      (MachineWord.N_to_word 1 1) = true).
    rewrite (scalar_board_data_register_frame s fetched body (ST.R_bitvector_64 ST.misa) Hfetch_frame
      ltac:(reflexivity)) by (reflexivity || discriminate). exact HS. }
  pose proof (scalar_paging_registers_from_hart h_read body eff Hbody Hpaging Hsatp) as Hbody_paging.
  assert (Hbody_controls : scalar_exact_board_sv39_controls 0x80000000 body).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hbody_frame. unfold scalar_exact_board_sv39_control_registers in Hin.
    destruct Hin as [<-|[<-|[<-|[<-|[]]]]]; simpl; tauto. }
  assert (Hbody_id : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0).
  { rewrite (scalar_board_data_register_frame s fetched body (ST.R_bitvector_64 ST.mhartid)
      Hfetch_frame ltac:(reflexivity)) by (reflexivity || discriminate).
    exact Hmhartid. }
  destruct Hbody_controls as [Hbody_pma Hbody_htif Hbody_user Hbody_sse Hbody_pbmt].
  pose proof (scalar_direct_success_translation_load_store_trace cfg cs tlb priv AccStore
    va walk pa tlb_data Hsource_data) as Hwalk_success.
  pose proof (scalar_successful_ram_transactions_routable board walk ram ram
    Hwalk_success Hwalk) as Hwalk_requests.
  pose proof (scalar_sail_board_ram_trace_routes 0x80000000 walk sys ram
    (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) Hwalk_requests Hwalk) as Hwalk_route.
  replace (scalar_source_board_ram sys ram) with sys in Hwalk_route
    by (unfold ram; destruct sys; reflexivity).
  set (store_data := scalar_store_payload w (read_xreg h_read rs2)).
  destruct (scalar_exact_board_translated_sig_lower_edge_store_pma_fault_from_walk
    h_read sys body va pa w walk tlb_data store_data Hedge Hactive_data Hsource_data Hwalk
    Hwalk_route Hbody Hbody_cache Hpaging Hsatp Hbody_pma Hbody_htif
    (fun _ => Hbody_user) Hbody_sse Hbody_pbmt Hlegal)
    as (translated & t_data & twrite & Hwalk_trace & Hptw & Hvirtual & Hstore &
      Hdata_bus & Hwalk_safe & Hproject & Htranslated & Hdata_cache & Htranslate_frame).
  change (R_hart h_data translated) in Htranslated.
  assert (Htranslated_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0).
  { rewrite Htranslate_frame by discriminate. exact Hbody_id. }
  pose proof (scalar_board_controls_through_translation s fetched translated Hfetch_frame
    Htranslate_frame) as Htranslated_frame.
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
               ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  set (ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va).
  destruct (sail_scalar_access_setup_from_pmm_profile board h_read body mem true w rs1 imm
    Hbody Hstatus Hbody_paging HS_body (scalar_board_controls_frame_pmm s body eff Hbody_frame Hpmm))
    as (ti & ta & tpage & Hinfo & Haddress & Hpage).
  assert (Hfetch_requests : scalar_ram_macro_requests board fetch_bus)
    by (eapply scalar_successful_ram_transactions_routable; eassumption).
  pose proof (scalar_sail_board_ram_trace_routes 0x80000000 fetch_bus sys ram
    (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) Hfetch_requests Hfetch_bus) as Hfetch_route.
  replace (scalar_source_board_ram sys ram) with sys in Hfetch_route
    by (unfold ram; destruct sys; reflexivity).
  unfold store_data in Hstore.
  rewrite scalar_store_payload_agrees in Hstore.
  change (store_scalar_using translate_addr_direct cfg cs priv [] tlb va w
    (word_to_le_bytes w (read_xreg h rs2)) data_trace (StoreFault exc va [] tlb_data)) in Hstore.
  change (bus_txns_step bus data_trace sys sys) in Hdata_bus.
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sample)) (sample, mem) false (sample, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (sail_run_hart_active_scalar_store_trap_from_virtual board h_read sample mem fetched mem body translated mem
    step_no w imm rs1 rs2 false ai (ST.Virtaddr va)
    (ST.register_lookup sail_priv_reg translated) ctx (sail_pc translated) t_dispatch [] t_fetch ti ta twrite
    Hdispatch Hreenter Hsail_fetch Hlanding (R_hart_xregs _ _ Hbody) Hinfo Haddress Hvirtual)
    as (reported & tbody & Hactive & _ & Hoffset).
  assert (Hoffset_zero : Sail.with_excinst_offset
    (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)) (ST.Virtaddr va) =
    ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)).
  { change (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg translated,
      scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va, sail_pc translated)) (ST.Virtaddr va) =
      ST.Trap (ST.register_lookup sail_priv_reg translated,
        scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va, sail_pc translated)).
    apply scalar_address_trap_offset_at_base. }
  assert (Hreported : reported = ctx).
  { pose proof (eq_trans Hoffset Hoffset_zero) as Heq. now inversion Heq. }
  subst reported.
  assert (Hbus : bus_txns_step bus (fetch_bus ++ data_trace) sys sys).
  { eapply bus_txns_step_append; [exact Hfetch_route|exact Hdata_bus]. }
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) as Hempty.
  assert (Hstore_full : store_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h)
    tlb va w (word_to_le_bytes w (read_xreg h rs2)) data_trace (StoreFault exc va [] tlb_data)).
  { now rewrite Hempty. }
  assert (Hdata_empty : hart_sbuf h_data = []) by exact Hempty.
  pose proof (IrqEquivActive.set_sbuf_nil_of_empty h_data Hdata_empty) as Hdata_buf.
  assert (Htrap_empty : hart_sbuf htrap = []).
  { unfold htrap. rewrite hart_sbuf_apply_trap. exact Hempty. }
  assert (Hboard : board_hart_step board 0%nat sys h (HBus (fetch_bus ++ data_trace)) htrap).
  { change (hart_step_direct cfg irqs mtime h (HBus (fetch_bus ++ data_trace)) htrap).
    unfold htrap. rewrite <- Hdata_buf at 1.
    exact (@StepUsing_StoreFault H translate_addr_direct HartEvent (fun _ ev => ev) cfg irqs mtime h
      fetch_bus data_trace 4 raw tlb ic w rs1 rs2 (sext64 imm) exc va [] tlb_data
      Hwait Hnone Hsource_fetch Hstore_full). }
  assert (Hsource_raw : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
    (mkHartMacroObservation (HTrap false code va) (fetch_bus ++ data_trace)) htrap sys).
  { pose proof (IrqEquivActive.set_sbuf_nil_of_empty htrap Htrap_empty) as Htrap'.
    rewrite <- Htrap' at 1.
    replace (fetch_bus ++ data_trace) with ((fetch_bus ++ data_trace) ++ map drain_txn (hart_sbuf htrap)) at 1
      by now rewrite Htrap_empty, app_nil_r.
    eapply LabeledMacro with (event := HBus (fetch_bus ++ data_trace)) (h1 := htrap) (b1 := sys).
    - exact Hempty.
    - apply LabeledBoundaryBus.
      unfold htrap. rewrite <- Hdata_buf at 1.
      exact (@StepUsing_StoreFault H translate_addr_direct (HartOutcome * HartEvent)
        SeqMacroOutcome.observe_event cfg irqs mtime h fetch_bus data_trace 4 raw tlb ic w rs1 rs2
        (sext64 imm) exc va [] tlb_data Hwait Hnone Hsource_fetch Hstore_full).
    - exact Hbus.
    - rewrite Htrap_empty. constructor. }
  pose proof (scalar_sail_board_clint_load_macro_schedule 0x80000000 sys h htrap (fetch_bus ++ data_trace)
    (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) Htrap_empty Hboard Hbus) as Hschedule.
  assert (Hkind : scalar_address_exception exc (ST.E_SAMO_Access_Fault tt)) by constructor.
  assert (Hbody_devices : R_sail_board_devices sys translated).
  { exact (scalar_fetch_data_preserves_board_devices sys s fetched translated Hfetch_frame
      Htranslate_frame Hdev). }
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
    rewrite (scalar_board_data_register_frame s fetched translated sail_reservation_addr_reg
      Hfetch_frame Htranslate_frame) by (reflexivity || discriminate).
    exact Hreservation. }
  assert (HS_translated : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa translated))
    (MachineWord.N_to_word 1 1) = true).
  { change (@eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) translated))
      (MachineWord.N_to_word 1 1) = true).
    now rewrite Htranslate_frame by discriminate. }
  destruct (scalar_exact_board_ordinary_trap_finalize_with_excinst_offset_with_controls
    0x80000000 sys h h_data s s_irq translated step_no exc (ST.E_SAMO_Access_Fault tt)
    va (ST.Virtaddr va) ctx _ t_irq tbody Hboundary Htranslated_mhartid
    Hkind Htranslated Hwait Hbody_devices Hbody_mip Hdata_cache Htranslated_frame Hbody_res HS_translated
    Hepc Hsd Hmachine Hvec Hirq (R_hart_active h s_irq Hirq_rel Hwait) (eq_sym Hoffset_zero) Hactive Hschedule)
    as (final & trace & Hsail & Hretired & Hround & Hfinal & Hfinal_controls).
  exists final, trace.
  split; [exact Hsource_raw|].
  split; [exact Hsail|].
  split; [exact Hretired|].
  split; [exact Hround|].
  split; [exact Hfinal|].
  split; [exact Hfinal_controls|].
  split; [exact Hproject|].
  split.
  { pose proof (scalar_successful_ram_transactions_routable board fetch_bus ram ram
      Hfetch_ok Hfetch_bus) as Hroutable.
    assert (Hfetch_range :
      Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) fetch_bus).
    { eapply Forall_impl; [|exact Hroutable]. intros txn Htxn. exact (proj1 Htxn). }
    pose proof (sail_board_ram_traffic_projects_empty 0x80000000 fetch_bus Hfetch_range)
      as Hfetch_mmio.
    change (board_mmio_trace board fetch_bus = []) in Hfetch_mmio.
    rewrite board_mmio_trace_app, Hfetch_mmio. exact Hproject. }
  intros actual_wait actual_final actual_mem actual_trace Hactual.
  exact (sail_macro_step_deterministic handle step_no false (fun _ => true) s mem
    actual_wait actual_final actual_mem actual_trace false final mem trace Hactual Hsail).
Qed.
