(** * Matched-fetch retirement of aligned translated compressed CLINT loads *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPostlude
  PCBridge ClockBridge FenceEquiv SailIrqUpdate SailBoardInputs HartStateEquiv ClintEquiv_Profile
  SailScalarPhysicalBus SailPhysicalBus SeqMacroOutcome TryStepSuccess XRegBridge
  IrqEquivTimerProfile IrqEquivSourceMipBridge IrqEquivUpdateFull SigEquiv BoundaryOutcomeAgreement
  ScalarAccessSourceBoardMacro ScalarMstatusModePreservation
  ScalarAccessPaging ScalarAccessPointerMask Sv39EquivPmpScan
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessDeviceLoadMacro
  ScalarAccessBoardMtimecmpRead ScalarAccessBoardMtimecmpFromFetch ScalarAccessBoardClintMacroSchedule BoardMmioTrace
  ScalarAccessFetchDataFrame ScalarAccessBoardExactPmaLoadBoardFinishLength ScalarAccessCounterGates
  ScalarAccessSampledNoIrq ScalarAccessBoardClintCheckedRead ScalarAccessBoardSoftwareMip
  ScalarAccessBoardControls ScalarAccessBoardPostlude ScalarAccessBoardCachePostlude
  ScalarAccessDirectTranslationCache ScalarAccessBoardTranslationProfile
  ScalarAccessUpdateMip ScalarAccessLoadState ScalarAccessBoardScalarSetup MisaPreservation
  MemComposition RamChunks StoreBuffer ScalarPagingProfilePreservation SatpModePreservation LrScEquiv
  PmpEquiv ScalarAccessPmpScan SailScalarPhysicalBusEmbed ScalarAccessPmaRangeComposition ScalarAccessSetupPmm
  ScalarAccessBareTranslation ScalarAccessVirtualRead ScalarAccessBoardBareMtimeReadable
  ScalarAccessBoardBareMtimeLoadMacro WfiBoundary ICacheBoundary ScalarAccessLoadRawDecode
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardSourceFetchTotal ScalarAccessSourceRamTrace ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile ScalarAccessBoardInitialBare
  MacroSchedule ScalarAccessBoardExactPmaFetchFaultSchedule.

Import ListNotations.
Open Scope Z_scope.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintTranslatedSplitLoadSuccessSetup ScalarAccessBoardExactPmaClintTranslatedSplitLoadProjection
  ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource RamChunks
  ScalarAccessRvcOrdinaryLoadDecode ScalarAccessActiveRvc ScalarAccessExecuteLoad JumpAlignment
  ScalarAccessVirtualEntry ScalarAccessLoadDestination ScalarAccessRetiredState ScalarAccessRetiredMacro ScalarAccessMacroObservation
  ScalarAccessBoardExactPmaCompressedLoadReflect.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_compressed_clint_translated_split_load_success_from_fetch `{FloatOps}
    sys h s step_no (half : word16) tlb ic pa_low pa_high tlb_mid tlb_data fetch_bus walk_low walk_high fetched tf second :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  let encoding := rvc_ordinary_load_encoding half in
  let instruction := rvc_load_instruction encoding in
  let w := rvc_load_width encoding in
  let rs := rvc_load_base encoding in
  let rd := rvc_load_destination encoding in
  let imm := rvc_load_offset encoding in
  let redirected := ST.LOAD (imm, ST.Regidx rs, ST.Regidx rd, false, width_bytes_Z w) in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let raw := zext32 half in
  let h_read := set_icache (set_tlb h tlb) ic in
  rvc_ordinary_load_bits half ->
  w = W8 ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) ram fetch_bus
    (FetchOk 2 raw (decode16 half) tlb ic) (ST.F_RVC half) tlb fetched tf ->
  icache_byte_matches_ram ram (hart_icache h) ->
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb (hart_priv h) AccLoad va walk_low (TransOk pa_low tlb_mid) ->
  scalar_uniform_width pa_low 4%nat = W4 ->
  scalar_clint_window pa_low 4 ->
  ~ scalar_clint_native_register_rejected pa_low W4 ->
  pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true ->
  translate_addr_direct cfg cs tlb_mid (hart_priv h) AccLoad (fst second) walk_high (TransOk pa_high tlb_data) ->
  scalar_clint_window pa_high 4 ->
  ~ scalar_clint_native_register_rejected pa_high W4 ->
  pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low ram ram ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high ram ram ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_pmm_disabled s eff ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists (vlow vhigh : word64) final trace,
    let bytes := word_to_le_bytes W4 vlow ++ word_to_le_bytes W4 vhigh in
    let value := le_bytes_to_sext64 w bytes in
    let h_write := write_xreg (set_icache (set_tlb h tlb_data) ic) rd value in
    let h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 2)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
    let low := (BusLoad pa_low W4 RData, BusOk vlow) in
    let high := (BusLoad pa_high W4 RData, BusOk vhigh) in
    let data_trace := walk_low ++ low :: walk_high ++ [high] in
    board_mmio_trace board (fetch_bus ++ data_trace) = [low; high] /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime
      (bus_route_step board (MasterHart 0)) h sys
      (mkHartMacroObservation HRetired (fetch_bus ++ data_trace)) h_final sys /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache h_final) /\
    scalar_board_controls_preserved s final.
Proof.
  intros irqs mtime ram mem s_irq sampled cs eff encoding instruction w rs rd imm redirected va raw h_read Hform Hwidth Hboundary Hwait Hnone Hmatch
    Hcoherent Hmis Hactive Hplan Hsrc_low Hwidth_low Hwindow_low Haccept_low Hallow_low
    Hsrc_high Hwindow_high Haccept_high Hallow_high Hwalk_low Hwalk_high Hstatus Hprofile Hsatp Hpmm0 Hlegal.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa_reg.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware
    Hwait_rel Hreservation Hzero Hmisa Hhartid].
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true).
  { rewrite Hmisa_reg. reflexivity. }
  destruct Hmatch as (Hsource_fetch & Hfetch_bus & _ & Hfetch & _ & Hfetched_cache & Hframe).
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_bus _ Hsource_fetch Hfetch_bus)
    as Hfetch_ok.
  assert (Hrequests : scalar_ram_macro_requests board fetch_bus).
  { eapply scalar_successful_ram_transactions_routable; eassumption. }
  assert (Hrange : Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) fetch_bus).
  { eapply Forall_impl; [|exact Hrequests]. intros t Hreq. exact (proj1 Hreq). }
  pose proof (scalar_sail_board_ram_trace_routes 0x80000000 fetch_bus sys ram Hsingle
    Hrequests Hfetch_bus) as Hroute.
  replace (scalar_source_board_ram sys ram) with sys in Hroute by (unfold ram; destruct sys; reflexivity).
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram fetch_bus 2
    raw (decode16 half) tlb ic ram ltac:(split; [reflexivity | apply Z.le_refl]) Hcoherent Hsource_fetch Hfetch_bus) as [Hicache _].
  assert (Hzero_irq : scalar_board_clock_filters_clear s_irq).
  { destruct Hzero as [Hcy Hir]. split; unfold s_irq;
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear s_irq (ST.register_lookup sail_priv_reg s_irq) Hzero_irq)
    as (Hcy & Hir).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (ti & Hirq & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hnone) as (td & Hdispatch).
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2)).
  destruct (scalar_fetch_data_hart_frame_at 2 h s_irq fetched body tlb ic
    Hirq_rel Hframe ltac:(intros; reflexivity)) as (_ & Hlanding & Hbody & Hnext & Hbody_frame).
  assert (Hpmm : scalar_pmm_disabled body eff).
  { eapply scalar_board_controls_frame_pmm; [|exact Hpmm0].
    exact (scalar_board_controls_from_sampled_data_frame s body Hbody_frame). }
  assert (Hbody_lookup : forall r, r <> sail_tlb_reg ->
    ST.register_beq r sail_nextpc_reg = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r body = ST.register_lookup r s).
  { intros r Htlb Hnextpc Hinc Hreg.
    unfold body, put_sail_nextpc.
    rewrite register_lookup_set_other, Hframe by assumption.
    unfold sampled. rewrite sample_retirement_lookup_other by exact Hinc.
    now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true).
  { rewrite Hbody_lookup by (reflexivity || discriminate). exact HS. }
  assert (Hbody_id : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0).
  { rewrite Hbody_lookup by (reflexivity || discriminate).
    exact Hhartid. }
  assert (Hbody_clint : R_clint_hart_zero (sys_clint sys) body).
  { destruct Hdev as [[Hmsip Hcmp Htime] _].
    constructor; rewrite Hbody_lookup by (reflexivity || discriminate); assumption. }
  assert (Hbody_controls : scalar_exact_board_sv39_controls 0x80000000 body).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. unfold scalar_exact_board_sv39_control_registers in Hin.
    destruct Hin as [<-|[<-|[<-|[<-|[]]]]]; apply Hbody_lookup; reflexivity || discriminate. }
  destruct Hbody_controls as [Hbody_pma Hbody_htif Hbody_ukte Hbody_sse Hbody_pbmt].
  assert (Hbody_cache : R_scalar_direct_translation_cache tlb body).
  { apply (scalar_direct_cache_lookup_frame tlb fetched); [|exact Hfetched_cache].
    unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hmis_wide : is_aligned va W8 = false) by (rewrite <- Hwidth; exact Hmis).
  assert (Hplan_wide : scalar_virtual_ranges true va W8 = [(va, 4%nat); second])
    by (rewrite <- Hwidth; exact Hplan).
  pose proof (scalar_exact_board_data_walk_routes cs (hart_priv h) tlb tlb_mid va pa_low
    AccLoad walk_low sys Hsingle Hsrc_low Hwalk_low) as Hroute_low.
  pose proof (scalar_exact_board_data_walk_routes cs (hart_priv h) tlb_mid tlb_data (fst second) pa_high
    AccLoad walk_high sys Hsingle Hsrc_high Hwalk_high) as Hroute_high.
  destruct (scalar_exact_board_clint_translated_split_load_success_setup h_read sys body imm rs
    pa_low pa_high second walk_low walk_high tlb_mid tlb_data
    Hmis_wide Hactive Hplan_wide Hsrc_low Hwidth_low Hwindow_low Haccept_low Hallow_low
    Hsrc_high Hwindow_high Haccept_high Hallow_high Hwalk_low Hwalk_high Hroute_low Hroute_high
    Hbody Hbody_cache Hprofile Hsatp Hstatus HS_body Hpmm Hbody_id
    Hbody_clint Hbody_pma Hbody_htif (fun _ => Hbody_ukte) Hbody_sse Hbody_pbmt Hlegal)
    as (translated & vlow & vhigh & tinfo & taddr & tread & Hinfo & Haddr & Hread & Hload &
      Hdata_bus & Htranslated & Hdata_cache & Htransition).
  set (bytes := word_to_le_bytes W4 vlow ++ word_to_le_bytes W4 vhigh).
  set (value := le_bytes_to_sext64 w bytes).
  set (h_data := set_icache (set_tlb h tlb_data) ic).
  set (h_write := write_xreg h_data rd value).
  set (h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 2)) []).
  set (sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram)).
  set (low := (BusLoad pa_low W4 RData, BusOk vlow) : BusTxn).
  set (high := (BusLoad pa_high W4 RData, BusOk vhigh) : BusTxn).
  set (data_trace := walk_low ++ low :: walk_high ++ [high]).
  set (body_out := sail_xwrite translated rd value).
  set (final := tick_clock_state (successful_try_step_state body_out)).
  change (R_hart h_data translated) in Htranslated.
  assert (Htranslated_lookup : forall r, r <> sail_tlb_reg ->
    ST.register_beq r sail_nextpc_reg = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r translated = ST.register_lookup r s).
  { intros r Htlb Hnextpc Hinc Hreg. rewrite Htransition by exact Htlb.
    exact (Hbody_lookup r Htlb Hnextpc Hinc Hreg). }
  assert (Htranslated_frame : scalar_fetch_data_reg_frame sampled translated).
  { eapply scalar_fetch_data_reg_frame_trans with (s' := body).
    - exact Hbody_frame.
    - intros r Htlb _. exact (Htransition r Htlb). }
  assert (Hnext_translated : sail_nextpc translated = bv_add_Z (hart_pc h) 2).
  { unfold sail_nextpc. rewrite Htransition by discriminate. exact Hnext. }
  assert (Hbytes : length bytes = width_bytes w).
  { unfold bytes. rewrite app_length, !length_word_to_le_bytes, Hwidth. reflexivity. }
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sampled)) (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  pose proof (R_hart_write_xreg h_data translated rd value Htranslated) as Hwrite.
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg body_out = ST.HART_ACTIVE tt).
  { apply (R_hart_active h_write body_out Hwrite).
    unfold h_write, h_data, write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); exact Hwait. }
  pose proof (R_hart_no_trigger_index h_write body_out Hwrite) as Htrigger.
  assert (Hsource_load : load_scalar_using translate_addr_direct cfg cs (hart_priv h) (hart_sbuf h)
      tlb va w data_trace (LoadOk bytes tlb_data)).
  { rewrite Hbuffer, Hwidth. exact Hload. }
  assert (Hbus : bus_txns_step (bus_route_step board (MasterHart 0)) (fetch_bus ++ data_trace) sys sys).
  { eapply bus_txns_step_append; [exact Hroute|exact Hdata_bus]. }
  assert (Hprojection : board_mmio_trace board (fetch_bus ++ data_trace) = [low; high]).
  { pose proof (sail_board_ram_traffic_projects_empty 0x80000000 fetch_bus Hrange) as Hfetch_mmio.
    pose proof (scalar_exact_board_data_walk_projects_no_mmio cs (hart_priv h) tlb tlb_mid va
      pa_low AccLoad walk_low ram Hsrc_low Hwalk_low) as Hlow_mmio.
    pose proof (scalar_exact_board_data_walk_projects_no_mmio cs (hart_priv h) tlb_mid tlb_data
      (fst second) pa_high AccLoad walk_high ram Hsrc_high Hwalk_high) as Hhigh_mmio.
    transitivity (low :: board_mmio_trace board [high]).
    - exact (scalar_exact_board_clint_split_read_projection fetch_bus walk_low walk_high [high]
        pa_low vlow Hfetch_mmio Hlow_mmio Hhigh_mmio Hwindow_low).
    - pose proof (scalar_exact_board_clint_singleton_load_projection pa_high W4
        (BusOk vhigh) Hwindow_high) as Hhigh_projection.
      change (board_mmio_trace board [high] = [high]) in Hhigh_projection.
      exact (f_equal (cons low) Hhigh_projection). }
  assert (HC : sail_misa_c_enabled fetched).
  { change (Sail._get_Misa_C (ST.register_lookup SailPostlude.sail_misa_reg fetched) =
      Z_to_bv 1 1).
    change (ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa) in Hmisa_reg.
    rewrite Hframe by discriminate.
    unfold sampled. rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity.
    rewrite Hmisa_reg. apply bv_eq. reflexivity. }
  destruct (rvc_ordinary_load_decode_execute_agrees reject_effects fetched half Hform HC)
    as (Hdecode & Hdecode_run & Hredirect).
  rewrite Hdecode in Hsource_fetch.
  change (fetch_instr_direct cfg h fetch_bus
    (FetchOk 2 raw (Some (I_Load w true rd rs (sext64 imm))) tlb ic)) in Hsource_fetch.
  destruct (sail_scalar_load_write_destination board h_data translated mem w true bytes rd Hbytes
    (fun _ => eq_refl) (R_hart_xregs _ _ Htranslated)) as (twrite & Hwrite_run & _).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  assert (Haddr_width : sail_run handle
    (Sail.get_transformed_data_addr (ST.Regidx rs) (Sail.sign_extend' 64 imm) (ST.Load ST.Data)
      ai (width_bytes_Z w))
    (body, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr va)) (body, mem) taddr).
  { rewrite Hwidth. exact Haddr. }
  assert (Hread_width : sail_run handle
    (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
    (body, mem) (Values.Ok (Z_to_bv (Z.to_N (8 * width_bytes_Z w)) (little_endian_to_bv 8 bytes)))
    (translated, mem) tread).
  { rewrite Hwidth. exact Hread. }
  pose proof (sail_vmem_read_explicit_success handle ltac:(intros T e [regs physical]; reflexivity)
    _ _ _ _ _ _ _ _ _ _ _ Haddr_width Hread_width) as Hexpl.
  destruct (sail_execute_load_from_access_info handle imm (ST.Regidx rs) (ST.Regidx rd) false w
    _ (body, mem) (translated, mem) (body_out, mem)
    tinfo (taddr ++ tread) twrite _ Hinfo Hexpl Hwrite_run) as (texec & Hexec & _).
  assert (Hexecute : sail_run handle (Sail.execute redirected) (body, mem)
    (ST.Retire_Success tt) (body_out, mem) texec) by exact Hexec.
  destruct (sail_scalar_run_hart_active_rvc_redirect board mem sampled fetched step_no half instruction
    redirected _ body_out false td [] tf texec HC Hdecode_run Hredirect Hdispatch
    Hreenter Hfetch Hlanding Hexecute) as (tbody & Hactive_run).
  destruct (sail_scalar_macro_retired_from_active board step_no false s mem s_irq body_out mem
    _ ti tbody Hirq (R_hart_active h s_irq Hirq_rel Hwait) Hactive_run Hactive_body Htrigger)
    as (trace & Hmacro).
  assert (Houtcome : sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired).
  { eapply sail_scalar_macro_observes_active.
    - exact Hirq.
    - exact (R_hart_active h s_irq Hirq_rel Hwait).
    - exact Hactive_run.
    - exact Hmacro.
    - rewrite (R_hart_active h s Hrel Hwait). reflexivity. }
  assert (Hlabel : hart_labeled_macro_step translate_addr_direct cfg irqs mtime
      (bus_route_step board (MasterHart 0)) h sys
      (mkHartMacroObservation HRetired (fetch_bus ++ data_trace)) h_final sys).
  { set (h_ret := retire_to h_write (bv_add_Z (hart_pc h) 2)).
    assert (Hret_empty : hart_sbuf h_ret = []).
    { unfold h_ret, h_write, h_data, retire_to, set_csr, set_pc, write_xreg.
      destruct (bool_decide (bv_unsigned rd = 0)); exact Hbuffer. }
    replace (fetch_bus ++ data_trace) with ((fetch_bus ++ data_trace) ++ map drain_txn (hart_sbuf h_ret))
      by (rewrite Hret_empty, app_nil_r; reflexivity).
    eapply LabeledMacro with (event := HBus (fetch_bus ++ data_trace)) (h1 := h_ret) (b1 := sys).
    - exact Hbuffer.
    - apply LabeledBoundaryBus.
      exact (@StepUsing_Load H translate_addr_direct (HartOutcome * HartEvent)%type
        (fun outcome event => (outcome, event)) cfg irqs mtime h
        fetch_bus data_trace 2 raw tlb ic w true rd rs (sext64 imm) bytes tlb_data
        Hwait Hnone Hsource_fetch Hsource_load).
    - exact Hbus.
    - rewrite Hret_empty. constructor. }
  assert (Hboard : board_hart_step board 0%nat sys h (HBus (fetch_bus ++ data_trace)) h_final).
  { change (hart_step_direct cfg irqs mtime h (HBus (fetch_bus ++ data_trace)) h_final).
    set (h_ret := retire_to h_write (bv_add_Z (hart_pc h) 2)).
    assert (Hret_empty : hart_sbuf h_ret = []).
    { unfold h_ret, h_write, h_data, retire_to, set_csr, set_pc, write_xreg.
      destruct (bool_decide (bv_unsigned rd = 0)); exact Hbuffer. }
    replace h_final with h_ret by (unfold h_final; fold h_ret; now destruct h_ret; cbn in Hret_empty; subst).
    exact (@StepUsing_Load H translate_addr_direct HartEvent (fun _ ev => ev) cfg irqs mtime h
      fetch_bus data_trace 2 raw tlb ic w true rd rs (sext64 imm) bytes tlb_data
      Hwait Hnone Hsource_fetch Hsource_load). }
  pose proof (scalar_sail_board_clint_load_macro_schedule 0x80000000 sys h h_final
      (fetch_bus ++ data_trace) Hhart0 eq_refl Hboard Hbus) as Hschedule.
  destruct (scalar_counter_gates_after_load_write cs s_irq translated rd value
    (R_hart_counter_inhibit _ _ Hirq_rel) Hcy Hir Htranslated_frame) as (Hcycle & Hretire).
  assert (Hcsr : hart_csr h_write = cs).
  { unfold h_write. rewrite MisaPreservation.write_xreg_preserves_csr. reflexivity. }
  rewrite <- Hcsr in Hcycle, Hretire.
  assert (Hnext_written : sail_nextpc body_out = bv_add_Z (hart_pc h) 2).
  { unfold body_out. now rewrite xwrite_preserves_sail_nextpc. }
  pose proof (scalar_retire_to_hart_agrees h_write body_out Hwrite Hcycle Hretire Htrigger) as Hretired.
  rewrite Hnext_written in Hretired.
  assert (Hrelated : R_hart h_final final).
  { unfold h_final. set (retired := retire_to h_write (bv_add_Z (hart_pc h) 2)) in *.
    assert (Hempty : hart_sbuf retired = []) by (exact (R_hart_sbuf_nil _ _ Hwrite)).
    replace (set_sbuf retired []) with retired.
    - exact Hretired.
    - destruct retired; cbn in Hempty. now subst. }
  assert (Hdevices : R_sail_board_devices sys_final final).
  { apply (scalar_successful_postlude_ticks_board_devices sys).
    apply scalar_ram_load_wb_preserves_board_devices.
    destruct Hdev as [_ Hsignals]. constructor.
    - destruct Hbody_clint as [Hmsip Hcmp Htime]. constructor;
        rewrite Htransition by discriminate; assumption.
    - unfold R_sail_sig in *.
      now rewrite !Htranslated_lookup by (reflexivity || discriminate). }
  assert (Htlb_final : hart_tlb h_final = tlb_data).
  { unfold h_final, h_write, h_data, retire_to, set_sbuf, set_pc, set_csr, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  assert (Hfinal_cache : R_scalar_direct_translation_cache (hart_tlb h_final) final).
  { rewrite Htlb_final. now apply scalar_ram_load_clock_preserves_direct_cache. }
  assert (Hfinal_controls : scalar_board_controls_preserved s final).
  { intros r Hin. unfold final, body_out.
    rewrite (scalar_board_controls_through_clock _ r Hin),
      (scalar_board_controls_through_xwrite _ _ _ r Hin).
    unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      apply Htranslated_lookup; reflexivity || discriminate. }
  assert (Hfinal_mip : scalar_mip_software_frame (hart_csr h_final) final).
  { unfold h_final, h_write, retire_to. cbn [set_sbuf set_pc set_csr hart_csr].
    rewrite MisaPreservation.write_xreg_preserves_csr.
    eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq);
      [reflexivity|reflexivity| |].
    - unfold final, body_out, sail_mip_raw, r_mip.
      rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
      rewrite sail_xwrite_lookup_other_number by (cbn [ST.num_of_register_bitvector_64]; lia).
      rewrite Htransition by discriminate.
      unfold body, put_sail_nextpc.
      rewrite register_lookup_set_other, Hframe by (reflexivity || discriminate).
      unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
    - eapply scalar_software_mip_frame_of_boundary; eassumption. }
  assert (Hexecution : scalar_board_macro_execution board step_no sys h s sys_final h_final final).
  { exact (scalar_board_macro_execution_from_ram_postlude board step_no sys h s
      h_final final ram trace Hschedule Hmacro eq_refl Hrelated Hdevices Hfinal_cache
      Hfinal_controls Hfinal_mip). }
  assert (Hwait_final : R_wfi_boundary h_final final).
  { apply R_wfi_boundary_active. unfold h_final, h_write, h_data, retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hwait. }
  assert (Hfinal_reservation : R_sail_reservation (hart_reservation h_final) final).
  { assert (Hkept : hart_reservation h_final = hart_reservation h).
    { unfold h_final, h_write, h_data, retire_to, write_xreg.
      destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
    unfold R_sail_reservation in *. rewrite Hkept.
    unfold final, body_out.
    rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    rewrite sail_xwrite_lookup_other_bucket by (intros; discriminate).
    now rewrite Htranslated_lookup by (reflexivity || discriminate). }
  assert (Hfinal_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final = Z_to_bv 64 0).
  { unfold final, body_out.
    rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    rewrite sail_xwrite_lookup_other_number by (cbn [ST.num_of_register_bitvector_64]; lia).
    rewrite Htransition by discriminate. exact Hbody_id. }
  exists vlow, vhigh, final, trace. cbv beta iota zeta. split; [exact Hprojection|]. split; [exact Hlabel|].
  split; [exact Hmacro|]. split; [exact Houtcome|].
  split; [exact (scalar_board_clocked_macro_from_controls _ _ _ _ _ _ _ _ Hexecution Hfinal_controls)|].
  split.
  2: { split; [|exact Hfinal_controls].
       change (icache_byte_matches_ram ram (hart_icache h_final)).
       unfold h_final, h_write, h_data, retire_to, write_xreg.
       destruct (bool_decide (bv_unsigned rd = 0)); exact Hicache. }
  constructor; try assumption.
  - intros hid Hhid.
    change (<[0%nat := h_final]> (sys_harts sys) !! hid = None).
    rewrite lookup_insert_ne by congruence. now apply Hsingle.
  - change (<[0%nat := h_final]> (sys_harts sys) !! 0%nat = Some h_final). apply lookup_insert_eq.
  - reflexivity.
  - eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hfinal_controls.
    cbn [scalar_exact_board_sv39_control_registers In] in Hin.
    cbn [scalar_board_control_registers In].
    destruct Hin as [<- | [<- | [<- | [<- | []]]]].
    + now left.
    + now right; left.
    + now right; right; right; right; right; right; left.
    + now right; right; right; right; right; left.
  - exact (scalar_board_clock_filters_preserved s final Hfinal_controls Hzero).
  - exact (scalar_board_silent_schedule_preserves_misa board sys sys_final Hschedule Hmisa).
Qed.

