(** * Compressed matched-fetch trap in the first translated CLINT store fragment *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps Decode PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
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
  ScalarAccessBoardCachePostlude ScalarAccessDirectTranslationCache ScalarAccessCounterGates
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  FenceEquiv PrivEquiv_MretSretMacro LrScEquiv WfiBoundary
  ScalarAccessBoardReservationProfile ScalarAccessBoardClockSchedule ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardPostlude ScalarAccessBoardSoftwareMip ScalarAccessBoardOrdinaryTrapFinalize
  ScalarAccessAlignedLoadPmpRun ScalarAccessAlignedPmpDenial
  ScalarAccessTranslatedAlignment ScalarAccessSourceTranslation ScalarAccessFaultAddress
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaRam ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessOrdinaryTrapState ScalarAccessOrdinaryTrapBoardFrame
  ScalarAccessBoardAmoMisaligned ScalarAccessRetiredMacro ScalarAccessTrappedMacro ScalarAccessMacroObservation
  ScalarAccessSupervisorTrap EcallEbreakEquiv EcallEbreakEquiv_TrapDispatch IrqEquivTrapBoundary
  StoreBuffer ScalarAccessExecuteStore ScalarAccessActiveStore ScalarAccessStoreTrapMacro
  ScalarAccessAlignedStorePmpRun ScalarAccessStoreMacro
  ScalarAccessBoardExactPmaAlignedLoadPmpTrap ScalarAccessBoardExactPmaVirtualFault ScalarAccessBoardExactPmaAddresses
  ScalarAccessDataPmaAccess ScalarAccessBoardExactPmaTrapExcinstOffsetFinalize.

From RocqVMProofs.SailEquiv Require Import ScalarAccessRvcOrdinaryStoreDecode
  ScalarAccessActiveRvc XRegBridge ScalarAccessPmaRangeComposition
  ScalarAccessFetchDataFrame ScalarAccessBoardExactPmaLoadBoardFinishLength
  JumpAlignment.
From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import IrqEquivActive ScalarAccessBoardClintMacroSchedule
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreRangeClassifiedFromWalk
  ScalarAccessBoardExactPmaClintTranslatedMisalignedStore
  ScalarAccessBoardExactPmaClintW8PlusFourStoreSource
  ScalarAccessBoardExactPmaClintStoreTrapFinalize SailIrqUpdate ClintEquiv_Profile
  SigEquiv BoardMmioTrace
  ScalarAccessBoardExactPmaClintSplitWindowSource.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_compressed_clint_translated_first_store_range_fault_from_fetch `{FloatOps}
    sys h s step_no (half : word16)
    tlb ic pa tlb_data fetch_bus walk len rest (denied : option nat) fetched t_fetch :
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
  let encoding := rvc_ordinary_store_encoding half in
  let w := rvc_store_width encoding in
  let instruction := rvc_store_instruction encoding in
  let rs1 := rvc_store_base encoding in
  let rs2 := rvc_store_data_register encoding in
  let imm := rvc_store_offset encoding in
  let redirected := ST.STORE (imm, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w) in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let raw := zext32 half in
  let exc := ExcStoreAccessFault in
  let chunk := scalar_uniform_width pa len in
  let candidate := fun i : nat => bv_add_Z pa (Z.of_nat i * width_bytes_Z chunk) in
  let permit := fun i => pmp_check (csr_pmp cs) eff (candidate i) chunk AccStore in
  let fault := match denied with
    | Some i => scalar_fault_address va pa (candidate i)
    | None => va
    end in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_data := set_icache (set_tlb h tlb_data) ic in
  let source := read_xreg h rs2 in
  let suffix := match denied with
    | Some _ => []
    | None =>
        let payload := le_bytes_to_word64
          (firstn (width_bytes chunk) (firstn len (word_to_le_bytes w source))) in
        [(BusStore pa chunk payload, BusFault)]
    end in
  let data_trace := walk ++ suffix in
  let written := sys in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  Forall scalar_ram_load_store_success fetch_bus ->
  rvc_ordinary_store_bits half ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_bus (FetchOk 2 raw (decode16 half) tlb ic) (ST.F_RVC half) tlb fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  0 < Z.of_nat len < width_bytes_Z w ->
  @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
    ST.returnM (Z.of_nat len, width_bytes_Z w - Z.of_nat len) ->
  scalar_virtual_ranges true va w = (va, len) :: rest ->
  scalar_clint_window pa (Z.of_nat len) ->
  scalar_aligned_odd_range pa len = false ->
  is_aligned va w = false ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) ->
  bus_txns_step ram_bus walk ram ram ->
  (match denied with
    | Some i => (i < len / width_bytes chunk)%nat /\
        (forall j, (j < i)%nat -> permit j = true) /\ permit i = false
    | None => (width_bytes chunk <= len)%nat /\ scalar_clint_native_register_rejected pa chunk /\
        forall i, (i < len / width_bytes chunk)%nat -> permit i = true
    end) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists final trace,
    let htrap := apply_trap h_data false code fault in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap written ram) in
    board_mmio_trace board data_trace = board_mmio_trace board suffix /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
      (mkHartMacroObservation (HTrap false code fault) (fetch_bus ++ data_trace)) htrap written /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code fault) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram handle mem ram_bus bus cs priv eff encoding w instruction rs1 rs2 imm redirected va raw exc chunk candidate permit fault code delegated vec h_read h_data
    source suffix data_trace written
    Hboundary Hwait Hnone Hfetch_ok Hform Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm
    Hlen Hsplit Hplan Hrange Hnative Halign Hactive_paging Hsource Hwalk Hbranch
    Hepc Hsd Hmachine Hvec.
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
  pose proof (scalar_board_controls_from_sampled_data_frame s body Hentry_frame) as Hbody_frame.
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body))
    (MachineWord.N_to_word 1 1) = true).
  { change (@eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) body))
      (MachineWord.N_to_word 1 1) = true).
    rewrite (scalar_board_sampled_data_register_frame s body Hentry_frame (ST.R_bitvector_64 ST.misa)) by (reflexivity || discriminate). exact HS. }
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_paging_registers_from_hart h_read body eff Hbody Hpaging Hsatp) as Hbody_paging.
  assert (Hbody_controls : scalar_exact_board_sv39_controls 0x80000000 body).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hbody_frame. unfold scalar_exact_board_sv39_control_registers in Hin.
    destruct Hin as [<-|[<-|[<-|[<-|[]]]]]; simpl; tauto. }
  assert (Hbody_id : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0).
  { rewrite (scalar_board_sampled_data_register_frame s body Hentry_frame (ST.R_bitvector_64 ST.mhartid))
      by (reflexivity || discriminate). exact Hmhartid. }
  destruct (scalar_exact_board_clint_translated_first_store_range_fault_from_walk
    va pa w len rest source denied h_read body tlb_data walk sys
    Hlen Hsplit Hplan Hrange Hnative Halign Hactive_paging Hsource Hwalk
    (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) Hbranch
    Hbody Hbody_cache Hpaging Hsatp Hbody_controls Hbody_id Hlegal)
    as (written_regs & t_translation & twrite & Hwalk_trace & Htranslate_frame
      & Hwritten_rel & Hwritten_cache & Htranslation & Hstore & Hdata_bus & Hprojection & Hvirtual).
  set (translated := written_regs).
  assert (Hwritten_frame : forall r : ST.register, r <> r_msip -> r <> r_mtimecmp -> r <> r_mtime ->
    ST.register_lookup r written_regs = ST.register_lookup r translated) by reflexivity.
  assert (Hbody_clint : R_clint_hart_zero (sys_clint sys) body).
  { destruct Hdev as [[Hmsip Hcmp Htime] Hsignals]. constructor;
      rewrite (scalar_board_sampled_data_register_frame s body Hentry_frame)
        by (reflexivity || discriminate); assumption. }
  assert (Hwritten_clint : R_clint_hart_zero (sys_clint written) written_regs).
  { destruct Hbody_clint. constructor; rewrite Htranslate_frame by discriminate; assumption. }
  change (R_hart h_data written_regs) in Hwritten_rel.
  assert (Hsample_translated : scalar_fetch_data_reg_frame sample translated).
  { eapply scalar_fetch_data_reg_frame_trans; [exact Hentry_frame|].
    intros r Htlb _. exact (Htranslate_frame r Htlb). }
  pose proof (scalar_board_controls_from_sampled_data_frame s translated Hsample_translated)
    as Htranslated_frame.
  pose proof (scalar_board_sampled_data_register_frame s translated Hsample_translated)
    as Htranslated_lookup.
  set (htrap := apply_trap h_data false code fault).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap written ram)).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  set (ctx := scalar_fault_context false false fault (Sail.zeros' 5)).
  destruct (sail_scalar_access_setup_from_pmm_profile board h_read body mem true w rs1 imm
    Hbody Hstatus Hbody_paging HS_body (scalar_board_controls_frame_pmm s body eff Hbody_frame Hpmm))
    as (ti & ta & tpage & Hinfo & Haddress & Hpage).
  assert (Hfetch_requests : scalar_ram_macro_requests board fetch_bus)
    by (eapply scalar_successful_ram_transactions_routable; eassumption).
  pose proof (scalar_sail_board_ram_trace_routes 0x80000000 fetch_bus sys ram
    (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) Hfetch_requests Hfetch_bus) as Hfetch_route.
  replace (scalar_source_board_ram sys ram) with sys in Hfetch_route
    by (unfold ram; destruct sys; reflexivity).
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
  destruct (rvc_ordinary_store_decode_execute_agrees reject_effects fetched half Hform HC)
    as (Hdecode & Hdecode_run & Hredirect).
  destruct (sail_rX_bits_runs reject_effects body rs2) as (tread & Hsource_reg).
  rewrite <- (R_hart_xregs _ _ Hbody rs2) in Hsource_reg.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsource_reg) as Hread_reg.
  destruct (sail_execute_store_trap_from_virtual handle ltac:(intros T e [regs physical]; reflexivity)
    imm (ST.Regidx rs1) (ST.Regidx rs2) w (read_xreg h_read rs2) ai (ST.Virtaddr va)
    (ST.register_lookup sail_priv_reg written_regs) ctx (sail_pc written_regs) (body, mem) (body, mem)
    (body, mem) (written_regs, mem) tread ti ta twrite Hread_reg Hinfo Haddress Hvirtual)
    as (reported & Hexec & _ & Hoffset).
  assert (Hexecute : sail_run handle (Sail.execute redirected) (body, mem)
    (ST.Trap (ST.register_lookup sail_priv_reg written_regs, reported, sail_pc written_regs)) (written_regs, mem)
    (tread ++ ti ++ ta ++ twrite)).
  { change (sail_run handle
      (Sail.execute_STORE imm (ST.Regidx rs2) (ST.Regidx rs1) (width_bytes_Z w))
      (body, mem) (ST.Trap (ST.register_lookup sail_priv_reg written_regs, reported, sail_pc written_regs))
      (written_regs, mem) (tread ++ ti ++ ta ++ twrite)).
    exact Hexec. }
  destruct (sail_scalar_run_hart_active_rvc_redirect board mem sample fetched step_no half instruction
    redirected _ written_regs false t_dispatch [] t_fetch _ HC Hdecode_run Hredirect Hdispatch
    Hreenter Hsail_fetch Hlanding Hexecute) as (tbody & Hactive).
  rewrite Hdecode in Hsource_fetch.
  change (fetch_instr_direct cfg h fetch_bus
    (FetchOk 2 raw (Some (I_Store w rs1 rs2 (sext64 imm))) tlb ic)) in Hsource_fetch.
  assert (Hbus : bus_txns_step bus (fetch_bus ++ data_trace) sys written).
  { eapply bus_txns_step_append; [exact Hfetch_route|exact Hdata_bus]. }
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) as Hempty.
  assert (Hstore_full : store_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h)
    tlb va w (word_to_le_bytes w (read_xreg h rs2)) data_trace (StoreFault exc fault [] tlb_data)).
  { now rewrite Hempty. }
  assert (Hdata_empty : hart_sbuf h_data = []) by exact Hempty.
  pose proof (IrqEquivActive.set_sbuf_nil_of_empty h_data Hdata_empty) as Hdata_buf.
  assert (Htrap_empty : hart_sbuf htrap = []).
  { unfold htrap. rewrite hart_sbuf_apply_trap. exact Hempty. }
  assert (Hboard : board_hart_step board 0%nat sys h (HBus (fetch_bus ++ data_trace)) htrap).
  { change (hart_step_direct cfg irqs mtime h (HBus (fetch_bus ++ data_trace)) htrap).
    unfold htrap. rewrite <- Hdata_buf at 1.
    exact (@StepUsing_StoreFault H translate_addr_direct HartEvent (fun _ ev => ev) cfg irqs mtime h
      fetch_bus data_trace 2 raw tlb ic w rs1 rs2 (sext64 imm) exc fault [] tlb_data
      Hwait Hnone Hsource_fetch Hstore_full). }
  assert (Hsource_raw : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
    (mkHartMacroObservation (HTrap false code fault) (fetch_bus ++ data_trace)) htrap written).
  { pose proof (IrqEquivActive.set_sbuf_nil_of_empty htrap Htrap_empty) as Htrap'.
    rewrite <- Htrap' at 1.
    replace (fetch_bus ++ data_trace) with ((fetch_bus ++ data_trace) ++ map drain_txn (hart_sbuf htrap)) at 1
      by now rewrite Htrap_empty, app_nil_r.
    eapply LabeledMacro with (event := HBus (fetch_bus ++ data_trace)) (h1 := htrap) (b1 := written).
    - exact Hempty.
    - apply LabeledBoundaryBus.
      unfold htrap. rewrite <- Hdata_buf at 1.
      exact (@StepUsing_StoreFault H translate_addr_direct (HartOutcome * HartEvent)
        SeqMacroOutcome.observe_event cfg irqs mtime h fetch_bus data_trace 2 raw tlb ic w rs1 rs2
        (sext64 imm) exc fault [] tlb_data Hwait Hnone Hsource_fetch Hstore_full).
    - exact Hbus.
    - rewrite Htrap_empty. constructor. }
  assert (Hwritten : written = BuildSysState (sys_harts sys) (sys_rom sys) ram (sys_clint written)
    (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)).
  { destruct sys. reflexivity. }
  assert (Hschedule : clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
    sys sys_final).
  { eapply rt_trans with (y := scalar_source_board htrap written ram).
    - apply rt_step. unfold scalar_source_board.
      replace ram with (sys_ram written) by (rewrite Hwritten; reflexivity).
      eapply Sys_HartBus with (hid := 0%nat) (sys1 := written);
        try eassumption. exact (scalar_exact_boundary_hart0 _ _ _ _ Hboundary).
    - apply rt_step. apply Sys_ClintTick. }
  assert (Hkind : scalar_address_exception exc (ST.E_SAMO_Access_Fault tt)) by constructor.
  assert (Hwritten_id : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) written_regs = Z_to_bv 64 0).
  { rewrite Hwritten_frame by discriminate.
    rewrite Htranslate_frame by discriminate.
    exact Hbody_id. }
  assert (Hwritten_control : scalar_board_controls_preserved s written_regs).
  { intros r Hin. unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      rewrite Hwritten_frame by discriminate; eapply Htranslated_frame; (simpl; tauto). }
  assert (Hwritten_devices : R_sail_board_devices written written_regs).
  { constructor; [exact Hwritten_clint|].
    destruct Hdev as [_ Hsig]. unfold R_sail_sig in *.
    assert (Hsig_state : sys_sig written = sys_sig sys)
      by (rewrite Hwritten at 1; reflexivity).
    rewrite Hsig_state.
    rewrite !Hwritten_frame by discriminate.
    rewrite !Htranslated_lookup by (reflexivity || discriminate). exact Hsig. }
  assert (Hwritten_mip : scalar_mip_software_frame (hart_csr h_data) written_regs).
  { apply (scalar_software_mip_frame_congr cs _ s_irq written_regs); [reflexivity|reflexivity| |].
    - unfold sail_mip_raw. rewrite Hwritten_frame by discriminate.
      rewrite Htranslate_frame by discriminate.
      unfold body, put_sail_nextpc.
      rewrite register_lookup_set_other by reflexivity.
      rewrite Hfetch_frame by discriminate.
      unfold sample. now rewrite sample_retirement_lookup_other by reflexivity.
    - exact (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask). }
  assert (Hwritten_res : R_sail_reservation (hart_reservation h_data) written_regs).
  { unfold R_sail_reservation in *.
    change (ST.register_lookup sail_reservation_addr_reg written_regs = hart_reservation h).
    rewrite Hwritten_frame by discriminate.
    rewrite Htranslated_lookup by (reflexivity || discriminate). exact Hreservation. }
  assert (HS_written : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa written_regs))
    (MachineWord.N_to_word 1 1) = true).
  { change (@eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) written_regs))
      (MachineWord.N_to_word 1 1) = true).
    rewrite Hwritten_frame by discriminate.
    rewrite Htranslated_lookup by (reflexivity || discriminate). exact HS. }
  set (written' := BuildSysState (sys_harts sys) (sys_rom sys) ram (sys_clint written)
    (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)).
  assert (Hwritten' : written = written') by exact Hwritten.
  assert (Hdevices' : R_sail_board_devices written' written_regs)
    by (rewrite <- Hwritten'; exact Hwritten_devices).
  assert (Hschedule' :
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
      sys (scalar_source_board_tick (scalar_source_board htrap written' ram)))
    by (rewrite <- Hwritten'; exact Hschedule).
  destruct (scalar_exact_board_clint_store_trap_finalize_with_controls
    0x80000000 sys (sys_clint written) h h_data s s_irq written_regs step_no exc
    (ST.E_SAMO_Access_Fault tt) fault (ST.Virtaddr va) reported _ t_irq tbody Hboundary
    Hwritten_id Hkind Hwritten_rel Hwait Hdevices'
    Hwritten_mip Hwritten_cache Hwritten_control Hwritten_res HS_written
    Hepc Hsd Hmachine Hvec Hirq (R_hart_active h s_irq Hirq_rel Hwait) Hoffset Hactive
    Hschedule')
    as (final & trace & Hsail & Hretired & Hround & Hfinal & Hfinal_controls).
  change (scalar_board_clocked_macro_execution board step_no sys h s
    (scalar_source_board_tick (scalar_source_board htrap written' ram)) htrap final) in Hround.
  change (R_scalar_exact_board_boundary 0x80000000
    (scalar_source_board_tick (scalar_source_board htrap written' ram)) htrap final) in Hfinal.
  rewrite <- Hwritten' in Hround, Hfinal.
  exists final, trace.
  exact (conj Hprojection (conj Hsource_raw
    (conj Hsail (conj Hretired (conj Hround (conj Hfinal Hfinal_controls)))))).
Qed.
