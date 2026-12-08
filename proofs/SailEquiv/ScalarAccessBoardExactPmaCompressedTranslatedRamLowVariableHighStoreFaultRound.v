(** * Matched fetch and fault retirement after a committed low RAM fragment *)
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
  ICacheBoundary ScalarAccessBoardBoundary ScalarAccessBoardFetchReplay ScalarAccessBoardSourceTranslationFault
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
  ScalarAccessBoardExactPmaTrapExcinstOffsetFinalizeRam ScalarAccessActiveRvcMemory
  ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaTimerOutcome
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintStoreTrapFinalize SailIrqUpdate ClintEquiv_Profile
  SigEquiv BoardMmioTrace
  ScalarAccessBoardExactPmaClintSplitWindowSource.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_compressed_translated_ram_low_variable_high_store_fault_from_fetch `{FloatOps}
    sys h s step_no (half : word16)
    tlb ic pa tlb_data fetch_bus walk_low walk_high len second tlb_mid fetched t_fetch (suffix : list BusTxn) (fault : vaddr) :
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
  let instruction := rvc_store_instruction encoding in
  let rs1 := rvc_store_base encoding in
  let rs2 := rvc_store_data_register encoding in
  let imm := rvc_store_offset encoding in
  let redirected := ST.STORE (imm, ST.Regidx rs2, ST.Regidx rs1, 8) in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let raw := zext32 half in
  let exc := ExcStoreAccessFault in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_data := set_icache (set_tlb h tlb_data) ic in
  let source := read_xreg h rs2 in
  let low_bytes := firstn len (word_to_le_bytes W8 source) in
  let buffer := sbuf_enqueue_bytes_aux pa low_bytes in
  let ram_mid := mem_write_bytes ram pa low_bytes in
  let mem_mid := mkSailPhysicalMemory rom ram_mid in
  let written := scalar_source_board_ram sys ram_mid in
  let data_trace := walk_low ++ scalar_drain_txns buffer ++ walk_high ++ suffix in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  Forall scalar_ram_load_store_success fetch_bus ->
  rvc_ordinary_store_bits half ->
  rvc_store_width encoding = W8 ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_bus (FetchOk 2 raw (decode16 half) tlb ic) (ST.F_RVC half) tlb fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa tlb_mid) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true ->
  (forall body,
    scalar_source_single_hart sys ->
    R_hart h_read body ->
    R_clint_hart_zero (sys_clint sys) body ->
    R_scalar_direct_translation_cache tlb body ->
    scalar_exact_board_sv39_controls 0x80000000 body ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0 ->
    exists high tdata,
      let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
        ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
      let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault in
      sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) 8 (scalar_store_payload W8 source)
        (ST.Store ST.Data) ai false false false)
        (body, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg high, ctx, sail_pc high)))
        (high, mem_mid) tdata /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 (word_to_le_bytes W8 source)
        data_trace (StoreFault ExcStoreAccessFault fault [] tlb_data) /\
      bus_txns_step bus data_trace sys written /\
      board_mmio_trace board data_trace = board_mmio_trace board suffix /\
      R_hart h_data high /\
      R_scalar_direct_translation_cache tlb_data high /\
      R_clint_hart_zero (sys_clint written) high /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r high = ST.register_lookup r body)) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  (forall addr byte, ic !! addr = Some byte ->
    bv_unsigned addr < bv_unsigned pa \/ bv_unsigned pa + Z.of_nat len <= bv_unsigned addr) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists final trace,
    let htrap := apply_trap h_data false code fault in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram_mid) in
    board_mmio_trace board data_trace = board_mmio_trace board suffix /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
      (mkHartMacroObservation (HTrap false code fault) (fetch_bus ++ data_trace)) htrap written /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem_mid trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code fault) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    scalar_board_controls_preserved s final /\
    icache_byte_matches_ram ram_mid (hart_icache htrap).
Proof.
  intros board cfg irqs mtime rom ram handle mem ram_bus bus cs priv eff encoding instruction rs1 rs2 imm redirected va raw exc code delegated vec h_read h_data
    source low_bytes buffer ram_mid mem_mid written data_trace
    Hboundary Hwait Hnone Hfetch_ok Hform Hencoding_width Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm
    Halign Hactive_paging Hplan Hsource_low Hallow_low Hrange_low Haccess Hcoherent Hdisjoint Hepc Hsd Hmachine Hvec.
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
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache
    0x80000000 h ram fetch_bus 2 raw _ tlb ic ram
    (conj eq_refl (Z.le_refl 0x80000000)) Hcoherent Hsource_fetch Hfetch_bus)) as Hicache.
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
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by (split; [reflexivity | apply Z.le_refl]).
  pose proof (scalar_paging_registers_from_hart h_read body eff Hbody Hpaging Hsatp) as Hbody_paging.
  assert (Hbody_controls : scalar_exact_board_sv39_controls 0x80000000 body).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hbody_frame. unfold scalar_exact_board_sv39_control_registers in Hin.
    clear - Hin. destruct Hin as [<-|[<-|[<-|[<-|[]]]]].
    - left. reflexivity.
    - right. left. reflexivity.
    - right. right. right. right. right. right. left. reflexivity.
    - right. right. right. right. right. left. reflexivity. }
  assert (Hbody_id : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0).
  { rewrite (scalar_board_sampled_data_register_frame s body Hentry_frame (ST.R_bitvector_64 ST.mhartid))
      by (reflexivity || discriminate). exact Hmhartid. }
  assert (Hbody_clint : R_clint_hart_zero (sys_clint sys) body).
  { destruct Hdev as [[Hmsip Hcmp Htime] Hsignals]. constructor;
      rewrite (scalar_board_sampled_data_register_frame s body Hentry_frame)
        by (reflexivity || discriminate); assumption. }
  destruct (Haccess body (scalar_exact_boundary_single_hart _ _ _ _ Hboundary)
    Hbody Hbody_clint Hbody_cache Hbody_controls Hbody_id)
    as (written_regs & twrite & Hvirtual & Hstore & Hdata_bus & Hprojection
      & Hwritten_rel & Hwritten_cache & Hwritten_clint & Hwritten_frame).
  set (exception := ST.E_SAMO_Access_Fault tt).
  assert (Hkind : scalar_address_exception exc exception) by constructor.
  set (ctx := scalar_address_exception_context exception fault).
  change (R_hart h_data written_regs) in Hwritten_rel.
  set (htrap := apply_trap h_data false code fault).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram_mid)).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  destruct (sail_scalar_access_setup_from_pmm_profile board h_read body mem true W8 rs1 imm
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
    imm (ST.Regidx rs1) (ST.Regidx rs2) W8 (read_xreg h_read rs2) ai (ST.Virtaddr va)
    (ST.register_lookup sail_priv_reg written_regs) ctx (sail_pc written_regs) (body, mem) (body, mem)
    (body, mem) (written_regs, mem_mid) tread ti ta twrite Hread_reg Hinfo Haddress Hvirtual)
    as (reported & Hexec & _ & Hoffset).
  assert (Hexecute : sail_run handle (Sail.execute redirected) (body, mem)
    (ST.Trap (ST.register_lookup sail_priv_reg written_regs, reported, sail_pc written_regs)) (written_regs, mem_mid)
    (tread ++ ti ++ ta ++ twrite)).
  { change (sail_run handle
      (Sail.execute_STORE imm (ST.Regidx rs2) (ST.Regidx rs1) 8)
      (body, mem) (ST.Trap (ST.register_lookup sail_priv_reg written_regs, reported, sail_pc written_regs))
      (written_regs, mem_mid) (tread ++ ti ++ ta ++ twrite)).
    exact Hexec. }
  assert (Hredirect_w8 : rvc_store_width (rvc_ordinary_store_encoding half) = W8)
    by exact Hencoding_width.
  cbv beta iota zeta in Hredirect, Hdecode.
  rewrite Hredirect_w8 in Hredirect.
  destruct (sail_scalar_run_hart_active_rvc_redirect_memory board mem mem_mid sample fetched step_no half instruction
    redirected _ written_regs false t_dispatch [] t_fetch _
    HC Hdecode_run Hredirect Hdispatch
    Hreenter Hsail_fetch Hlanding Hexecute) as (tbody & Hactive).
  rewrite Hdecode in Hsource_fetch.
  unfold encoding in Hencoding_width. rewrite Hencoding_width in Hsource_fetch.
  change (fetch_instr_direct cfg h fetch_bus
    (FetchOk 2 raw (Some (I_Store W8 rs1 rs2 (sext64 imm))) tlb ic)) in Hsource_fetch.
  assert (Hbus : bus_txns_step bus (fetch_bus ++ data_trace) sys written).
  { eapply bus_txns_step_append; [exact Hfetch_route|exact Hdata_bus]. }
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) as Hempty.
  assert (Hstore_full : store_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h)
    tlb va W8 (word_to_le_bytes W8 (read_xreg h rs2)) data_trace (StoreFault exc fault [] tlb_data)).
  { now rewrite Hempty. }
  assert (Hdata_empty : hart_sbuf h_data = []) by exact Hempty.
  pose proof (IrqEquivActive.set_sbuf_nil_of_empty h_data Hdata_empty) as Hdata_buf.
  assert (Htrap_empty : hart_sbuf htrap = []).
  { unfold htrap. rewrite hart_sbuf_apply_trap. exact Hempty. }
  assert (Hboard : board_hart_step board 0%nat sys h (HBus (fetch_bus ++ data_trace)) htrap).
  { change (hart_step_direct cfg irqs mtime h (HBus (fetch_bus ++ data_trace)) htrap).
    unfold htrap. rewrite <- Hdata_buf at 1.
    exact (@StepUsing_StoreFault H translate_addr_direct HartEvent (fun _ ev => ev) cfg irqs mtime h
      fetch_bus data_trace 2 raw tlb ic W8 rs1 rs2 (sext64 imm) exc fault [] tlb_data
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
        SeqMacroOutcome.observe_event cfg irqs mtime h fetch_bus data_trace 2 raw tlb ic W8 rs1 rs2
        (sext64 imm) exc fault [] tlb_data Hwait Hnone Hsource_fetch Hstore_full).
    - exact Hbus.
    - rewrite Htrap_empty. constructor. }
  assert (Hschedule : clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
    sys sys_final).
  { eapply rt_trans with (y := scalar_source_board htrap sys ram_mid).
    - apply rt_step.
      change (sys_step board sys EvSilent (scalar_source_board htrap written (sys_ram written))).
      unfold scalar_source_board.
      eapply Sys_HartBus with (hid := 0%nat) (sys1 := written);
        try eassumption. exact (scalar_exact_boundary_hart0 _ _ _ _ Hboundary).
    - apply rt_step. apply Sys_ClintTick. }
  assert (Hwritten_id : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) written_regs = Z_to_bv 64 0).
  { rewrite Hwritten_frame by discriminate. exact Hbody_id. }
  assert (Hwritten_control : scalar_board_controls_preserved s written_regs).
  { intros r Hin.
    rewrite Hwritten_frame by
      (clear - Hin; unfold scalar_board_control_registers in Hin;
       destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; discriminate).
    exact (Hbody_frame r Hin). }
  assert (Hwritten_devices : R_sail_board_devices sys written_regs).
  { constructor; [exact Hwritten_clint|].
    destruct Hdev as [_ Hsig]. unfold R_sail_sig in *.
    rewrite !Hwritten_frame by discriminate.
    rewrite !(scalar_board_sampled_data_register_frame s body Hentry_frame _) by (reflexivity || discriminate).
    exact Hsig. }
  assert (Hwritten_mip : scalar_mip_software_frame (hart_csr h_data) written_regs).
  { apply (scalar_software_mip_frame_congr cs _ s_irq written_regs); [reflexivity|reflexivity| |].
    - unfold sail_mip_raw. rewrite Hwritten_frame by discriminate.
      unfold body, put_sail_nextpc.
      rewrite register_lookup_set_other by reflexivity.
      rewrite Hfetch_frame by discriminate.
      unfold sample. now rewrite sample_retirement_lookup_other by reflexivity.
    - exact (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask). }
  assert (Hwritten_res : R_sail_reservation (hart_reservation h_data) written_regs).
  { unfold R_sail_reservation in *.
    change (ST.register_lookup sail_reservation_addr_reg written_regs = hart_reservation h).
    rewrite Hwritten_frame by discriminate.
    rewrite (scalar_board_sampled_data_register_frame s body Hentry_frame _) by (reflexivity || discriminate).
    exact Hreservation. }
  assert (HS_written : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa written_regs))
    (MachineWord.N_to_word 1 1) = true).
  { change (@eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) written_regs))
      (MachineWord.N_to_word 1 1) = true).
    rewrite Hwritten_frame by discriminate. exact HS_body. }
  destruct (scalar_exact_board_ordinary_trap_finalize_with_excinst_offset_after_ram_with_controls
    0x80000000 sys h h_data s s_irq written_regs ram_mid step_no exc
    exception fault (ST.Virtaddr va) reported _ t_irq tbody Hboundary
    Hwritten_id Hkind Hwritten_rel Hwait Hwritten_devices
    Hwritten_mip Hwritten_cache Hwritten_control Hwritten_res HS_written
    Hepc Hsd Hmachine Hvec Hirq (R_hart_active h s_irq Hirq_rel Hwait) Hoffset Hactive
    Hschedule)
    as (final & trace & Hsail & Hretired & Hround & Hfinal & Hfinal_controls).
  assert (Hic : hart_icache htrap = ic).
  { unfold htrap, apply_trap, take_trap. cbn beta zeta. destruct (negb _ && _); reflexivity. }
  assert (Hicache_final : icache_byte_matches_ram ram_mid (hart_icache htrap)).
  { rewrite Hic. intros addr byte Hhit. unfold ram_mid.
    assert (Hlength : Z.of_nat (length low_bytes) = Z.of_nat len).
    { pose proof (proj1 (scalar_paged_two_range_split va W8 len second Hplan)) as Hbound.
      change (0 < Z.of_nat len < 8) in Hbound.
      unfold low_bytes. rewrite length_firstn, length_word_to_le_bytes.
      rewrite Nat.min_l; [reflexivity|]. cbn [width_bytes]. lia. }
    rewrite mem_write_bytes_frame.
    - exact (Hicache addr byte Hhit).
    - rewrite Hlength. unfold sail_physical_byte_range in Hrange_low.
      apply bool_decide_eq_true_1 in Hrange_low. clear - Hrange_low.
      change (0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + Z.of_nat len <= 0x100000000) in Hrange_low.
      change (bv_unsigned pa + Z.of_nat len < 18446744073709551616). lia.
    - rewrite Hlength. exact (Hdisjoint addr byte Hhit). }
  exists final, trace.
  exact (conj Hprojection (conj Hsource_raw
    (conj Hsail (conj Hretired (conj Hround (conj Hfinal (conj Hfinal_controls Hicache_final))))))).
Qed.
