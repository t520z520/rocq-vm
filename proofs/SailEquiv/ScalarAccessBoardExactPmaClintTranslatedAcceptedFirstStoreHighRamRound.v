(** * A CLINT store prefix followed by translated RAM retirement *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import IrqEquivTimerProfile SailBridge SailRun SailMacro SailPostlude
  PCBridge ClockBridge FenceEquiv SailIrqUpdate SailBoardInputs HartStateEquiv ClintEquiv_Profile
  SailScalarPhysicalBus SailPhysicalBus SeqMacro SeqMacroOutcome TryStepSuccess XRegBridge
  IrqEquivTimerProfile IrqEquivSourceMipBridge IrqEquivUpdateFull SigEquiv BoundaryOutcomeAgreement
  ScalarAccessSourceBoardMacro ScalarMstatusModePreservation
  ScalarAccessPaging ScalarAccessPointerMask Sv39EquivPmpScan
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessDeviceLoadMacro
  ScalarAccessBoardMtimecmpRead ScalarAccessBoardMtimecmpFromFetch ScalarAccessBoardClintMacroSchedule BoardMmioTrace
  ScalarAccessFetchDataFrame ScalarAccessCounterGates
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
  MacroSchedule ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaBareDeviceStoreWidth ScalarAccessBoardClintHartFrame
  ScalarAccessExecuteStore ScalarAccessActiveStore ScalarAccessVirtualEntry
  ScalarAccessRetiredMacro ScalarAccessRetiredState ScalarAccessMacroObservation
  ScalarAccessStoreRawDecode EcallEbreakEquiv MachineRegisterEquiv.

From RocqVMProofs.SailEquiv Require Import Sv39EquivWalkBody ScalarAccessSourceTranslation
  ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaClintTranslatedAlignedStoreSuccessBridge.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTimerOutcome.

Import ListNotations.
Open Scope Z_scope.


From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreHighRamFromWalk
  ScalarAccessBoardExactPmaMixedStoreDrain
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Theorem scalar_exact_board_clint_translated_first_store_ram_high_from_fetch_dispatch `{FloatOps}
    sys h s step_no (imm : mword 12) (rs1 rs2 : reg_id) len raw decoded result tlb ic fetch_bus fetched tf
    (va pa pa_high : paddr) second walk_low walk_high tlb_mid tlb_data :
  let w := W8 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let h_read := set_icache (set_tlb h tlb) ic in
  let value := read_xreg h rs2 in
  let payload := le_bytes_to_word64 (firstn 4 (firstn 4 (word_to_le_bytes w value))) in
  let txn := (BusStore pa W4 payload, BusOk (Z_to_bv 64 0)) in
  let written := ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge.scalar_clint_accepted_low_written
    sys payload in
  let high_bytes := skipn 4 (word_to_le_bytes w value) in
  let buffer := sbuf_enqueue_bytes_aux pa_high high_bytes in
  let ram' := mem_write_bytes ram pa_high high_bytes in
  let mem' := mkSailPhysicalMemory (sys_rom sys) ram' in
  let h_body := set_sbuf (set_icache (set_tlb h tlb_data) ic) [] in
  let h_pending := retire_to (set_sbuf h_body buffer) (bv_add_Z (hart_pc h) len) in
  let h_final := set_sbuf h_pending [] in
  let data_trace := walk_low ++ txn :: walk_high in
  let trace_bus := (fetch_bus ++ data_trace) ++ scalar_drain_txns buffer in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) ram fetch_bus
    (FetchOk len raw decoded tlb ic) result tlb fetched tf ->
  decoded = Some (I_Store w rs1 rs2 (sext64 imm)) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  va = bv_add (read_xreg h rs1) (sext64 imm) ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_pmm_disabled s eff ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb (hart_priv h) AccStore va walk_low (TransOk pa tlb_mid) ->
  scalar_uniform_width pa 4%nat = W4 ->
  scalar_clint_window pa 4 ->
  ~ scalar_clint_native_register_rejected pa W4 ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  translate_addr_direct cfg cs tlb_mid (hart_priv h) AccStore (fst second) walk_high (TransOk pa_high tlb_data) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa_high 4 pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high 4 = true ->
  (icache_byte_matches_ram ram' ic \/
   (forall addr byte, ic !! addr = Some byte ->
    bv_unsigned addr < bv_unsigned pa_high \/ bv_unsigned pa_high + 4 <= bv_unsigned addr)) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low ram ram ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high ram ram ->
  (forall body_out t_dispatch t_reenter t_exec,
    sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) None (sampled, mem) t_dispatch ->
    sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) false (sampled, mem) t_reenter ->
    ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
    sail_run handle (Sail.execute_STORE imm (ST.Regidx rs2) (ST.Regidx rs1) (width_bytes_Z w))
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) len), mem)
      (ST.Retire_Success tt) (body_out, mem') t_exec ->
    exists info tr, sail_run handle (Sail.run_hart_active step_no)
      (sampled, mem) (ST.Step_Execute (ST.Retire_Success tt, info)) (body_out, mem') tr) ->
  exists final trace,
    let sys_committed := scalar_source_board_ram written ram' in
    let sys_final := scalar_source_board_tick (scalar_source_board h_final written ram') in
    scalar_exact_board_timer_effect sys txn written /\
    board_mmio_trace board trace_bus = [txn] /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime (bus_route_step board (MasterHart 0))
      h sys (mkHartMacroObservation HRetired trace_bus) h_final sys_committed /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem' trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache h_final) /\
    scalar_board_controls_preserved s final.
Proof.
  intros w irqs mtime ram mem s_irq sampled cs eff h_read value payload txn written high_bytes buffer ram' mem' h_body h_pending h_final data_trace trace_bus
    Hboundary Hwait Hnone Hmatch Hdecode_src Hcoherent Hva Hstatus Hprofile Hsatp Hpmm0 Hlegal
    Halign Hactive_paging Hplan Hsource_low Hwidth Hwindow Haccept Hallow
    Hsource_high Hallow_high Hrange_high Hcache_write Hwalk_low Hwalk_high Hdispatch_run.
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
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram fetch_bus len
    raw decoded tlb ic ram ltac:(split; [reflexivity | apply Z.le_refl]) Hcoherent Hsource_fetch Hfetch_bus) as [Hicache _].
  rewrite Hdecode_src in Hsource_fetch.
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
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) len)).
  destruct (scalar_fetch_data_hart_frame_at len h s_irq fetched body tlb ic
    Hirq_rel Hframe ltac:(intros; reflexivity)) as (_ & Hlanding & Hbody & Hnext & Hbody_frame).
  pose proof (scalar_paging_registers_from_hart h_read body eff Hbody Hprofile Hsatp) as Hpaging.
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
  assert (Hpmm : scalar_pmm_disabled body eff).
  { eapply scalar_board_controls_frame_pmm; [|exact Hpmm0].
    intros r Hin. unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      apply Hbody_lookup; reflexivity || discriminate. }
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true).
  { rewrite Hbody_lookup by (reflexivity || discriminate). exact HS. }
  assert (Hbody_id : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0).
  { rewrite Hbody_lookup by (reflexivity || discriminate).
    exact Hhartid. }
  assert (Hbody_clint : R_clint_hart_zero (sys_clint sys) body).
  { destruct Hdev as [[Hmsip Hcmp Htime] _].
    constructor; rewrite Hbody_lookup by (reflexivity || discriminate); assumption. }
  assert (Hbody_pma : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) body =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Hbody_lookup by (reflexivity || discriminate).
    exact (scalar_exact_board_sv39_pma _ _ Hcontrols). }
  assert (Hbody_controls : scalar_exact_board_sv39_controls 0x80000000 body).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. unfold scalar_exact_board_sv39_control_registers in Hin.
    destruct Hin as [<-|[<-|[<-|[<-|[]]]]]; apply Hbody_lookup; reflexivity || discriminate. }
  assert (Hbody_cache : R_scalar_direct_translation_cache tlb body).
  { apply (scalar_direct_cache_lookup_frame tlb fetched); [|exact Hfetched_cache].
    unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  destruct (sail_scalar_access_setup_from_pmm_profile board h_read body mem true w rs1 imm
    Hbody Hstatus Hpaging HS_body Hpmm) as (tinfo & taddr & tpage & Hinfo & Haddr & Hpage).
  change (sail_run handle
    (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.sign_extend' 64 imm) (ST.Store ST.Data) ai
      (width_bytes_Z w)) (body, mem)
    (ST.Ext_DataAddr_OK (ST.Virtaddr (bv_add (read_xreg h rs1) (sext64 imm)))) (body, mem) taddr) in Haddr.
  rewrite <- Hva in Haddr.
  destruct (scalar_exact_board_clint_translated_first_store_ram_high_from_walks
    h_read sys body va pa pa_high second walk_low walk_high tlb_mid tlb_data value
    Halign Hactive_paging Hplan Hsource_low Hwidth Hwindow Haccept Hallow
    Hsource_high Hallow_high Hrange_high Hwalk_low Hwalk_high
    Hsingle Hbody Hbody_clint Hbody_cache Hprofile Hsatp Hbody_controls Hbody_id Hlegal)
    as (translated & mid & body_out & ttrans_low & ttrans_high & twrite
      & Htranslation_low & Htranslation_high & Hptw_low & Hptw_high & Hwrite & Hstore & Hdata_bus
      & Hdrain & Heffect & Hproject & Hwritten_rel & Hdata_cache & Hclint_written & Hregister_frame).
  set (sys_written := written).
  set (sys_committed := scalar_source_board_ram written ram').
  set (sys_final := scalar_source_board_tick (scalar_source_board h_final written ram')).
  set (final := tick_clock_state (successful_try_step_state body_out)).
  destruct (sail_rX_bits_runs reject_effects body rs2) as [tread HrX].
  rewrite <- (R_hart_xregs h_read body Hbody rs2) in HrX.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ HrX) as HrX_physical.
  assert (Hexpl : sail_run handle
    (Sail.vmem_write_explicit (ST.Regidx rs1) (Sail.sign_extend' 64 imm) (width_bytes_Z w)
      (scalar_store_payload w value) (ST.Store ST.Data) ai false false false)
    (body, mem) (Values.Ok true) (body_out, mem') (taddr ++ twrite)).
  { eapply sail_vmem_write_explicit_success;
      [intros T e [regs physical]; reflexivity | exact Haddr | exact Hwrite]. }
  destruct (sail_execute_store_from_access_info handle imm (ST.Regidx rs1) (ST.Regidx rs2)
    w value true (body, mem) (body, mem) (body_out, mem') tread tinfo (taddr ++ twrite)
    ai HrX_physical Hinfo Hexpl) as (texec & Hexec & _).
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sampled)) (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (Hdispatch_run body_out td [] texec Hdispatch Hreenter Hlanding Hexec)
    as (info & tbody & Hactive).
  assert (Hhart_body : R_hart h_body body_out).
  { replace h_body with (set_tlb h_read tlb_data) by
      (unfold h_body, h_read, set_sbuf, set_icache, set_tlb; destruct h;
        cbn in Hbuffer; subst; reflexivity).
    exact Hwritten_rel. }
  assert (Hpost_active : ST.register_lookup SailPostlude.sail_hart_state_reg body_out = ST.HART_ACTIVE tt)
    by exact (R_hart_active h_body body_out Hhart_body Hwait).
  pose proof (R_hart_no_trigger_index h_body body_out Hhart_body) as Htrigger.
  destruct (sail_scalar_macro_retired_from_active board step_no false s mem s_irq body_out mem'
    _ ti tbody Hirq (R_hart_active h s_irq Hirq_rel Hwait) Hactive Hpost_active Htrigger)
    as (trace & Hmacro).
  assert (Hsrc_store : store_scalar_using translate_addr_direct cfg cs (hart_priv h) (hart_sbuf h)
    tlb (bv_add (read_xreg h rs1) (sext64 imm)) w (word_to_le_bytes w value) data_trace (StoreOk buffer tlb_data)).
  { rewrite Hbuffer, <- Hva. exact Hstore. }
  assert (Hboard : board_hart_step board 0%nat sys h (HBus (fetch_bus ++ data_trace)) h_pending).
  { exact (@StepUsing_Store H translate_addr_direct HartEvent (fun _ ev => ev) cfg irqs mtime h
      fetch_bus data_trace len raw tlb ic w rs1 rs2 (sext64 imm) buffer tlb_data
      Hwait Hnone Hsource_fetch Hsrc_store). }
  assert (Hbus : bus_txns_step (bus_route_step board (MasterHart 0)) (fetch_bus ++ data_trace) sys written).
  { eapply bus_txns_step_append; [exact Hroute|exact Hdata_bus]. }
  assert (Hdrain_requests : scalar_ram_macro_requests board (scalar_drain_txns buffer)).
  { eapply scalar_successful_ram_transactions_routable.
    - apply scalar_drain_trace_succeeds.
    - exact Hdrain. }
  assert (Hsingle_written : scalar_source_single_hart written) by exact Hsingle.
  assert (Hdrain_bus : bus_txns_step (bus_route_step board (MasterHart 0))
    (scalar_drain_txns buffer) written sys_committed).
  { exact (scalar_sail_board_ram_trace_routes 0x80000000 _ _ _
      Hsingle_written Hdrain_requests Hdrain). }
  assert (Hlabel : hart_labeled_macro_step translate_addr_direct cfg irqs mtime
      (bus_route_step board (MasterHart 0)) h sys
      (mkHartMacroObservation HRetired trace_bus) h_final sys_committed).
  { unfold trace_bus, h_final.
    eapply LabeledMacro with (event := HBus (fetch_bus ++ data_trace)) (h1 := h_pending) (b1 := written).
    - exact Hbuffer.
    - apply LabeledBoundaryBus.
      exact (@StepUsing_Store H translate_addr_direct (HartOutcome * HartEvent)%type (fun outcome event => (outcome, event))
        cfg irqs mtime h fetch_bus data_trace len raw tlb ic w rs1 rs2 (sext64 imm) buffer tlb_data
        Hwait Hnone Hsource_fetch Hsrc_store).
    - exact Hbus.
    - exact Hdrain_bus. }
  set (sys_pending := scalar_source_board h_pending written ram).
  assert (Hschedule : clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
    sys sys_final).
  { eapply rt_trans with (y := sys_pending).
    - apply rt_step. unfold sys_pending, scalar_source_board.
      eapply Sys_HartBus with (hid := 0%nat) (sys1 := written); eassumption.
    - eapply rt_trans with (y := scalar_source_board h_final written ram').
      + assert (Hdrain_schedule : clos_refl_trans SysState
          (fun before after => sys_step board before EvSilent after) sys_pending
          (scalar_source_board (set_sbuf h_pending []) sys_pending ram')).
        { apply scalar_exact_board_store_buffer_schedule with (entries := buffer).
          - intros hid Hhid.
            change (<[0%nat := h_pending]> (sys_harts written) !! hid = None).
            rewrite lookup_insert_ne by congruence. now apply Hsingle_written.
          - change (<[0%nat := h_pending]> (sys_harts written) !! 0%nat = Some h_pending).
            apply lookup_insert_eq.
          - reflexivity.
          - exact Hdrain. }
        assert (Hoverwrite : scalar_source_board (set_sbuf h_pending []) sys_pending ram' =
          scalar_source_board h_final written ram').
        { unfold h_final, sys_pending, scalar_source_board. simpl.
          now rewrite insert_insert. }
        now rewrite Hoverwrite in Hdrain_schedule.
      + apply rt_step. apply Sys_ClintTick. }
  assert (Houtcome : sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired).
  { eapply sail_scalar_macro_observes_active.
    - exact Hirq.
    - exact (R_hart_active h s_irq Hirq_rel Hwait).
    - exact Hactive.
    - exact Hmacro.
    - rewrite (R_hart_active h s Hrel Hwait). reflexivity. }
  destruct (scalar_counter_gates_after_fetch_data cs s_irq body
    (R_hart_counter_inhibit _ _ Hirq_rel) Hcy Hir Hbody_frame) as (Hcycle & Hretire).
  assert (Hcycle_out : clock_gate body_out (ST.register_lookup sail_priv_reg body_out) =
    negb (bv_bit (csr_mcountinhibit cs) 0)).
  { unfold clock_gate. rewrite !Hregister_frame by discriminate. exact Hcycle. }
  assert (Hretire_out : ST.register_lookup sail_minstret_increment_reg body_out =
    negb (bv_bit (csr_mcountinhibit cs) 2)).
  { rewrite Hregister_frame by discriminate. exact Hretire. }
  assert (Hnext_out : sail_nextpc body_out = bv_add_Z (hart_pc h) len).
  { unfold sail_nextpc. rewrite Hregister_frame by discriminate. exact Hnext. }
  assert (Hrelated : R_hart h_final final).
  { unfold h_final, h_pending, final. rewrite <- Hnext_out.
    change (R_hart (retire_to h_body (sail_nextpc body_out))
      (tick_clock_state (successful_try_step_state body_out))).
    exact (scalar_retire_to_hart_agrees _ _ Hhart_body Hcycle_out Hretire_out Htrigger). }
  assert (Hbody_out_lookup : forall r, r <> sail_tlb_reg ->
    ST.register_beq r sail_nextpc_reg = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false -> r <> r_mtime -> r <> r_mtimecmp -> r <> r_msip ->
    ST.register_lookup r body_out = ST.register_lookup r s).
  { intros r Htlb Hnpc Hinc Hnot_mip Hnot_time Hnot_cmp Hnot_ip.
    rewrite Hregister_frame by assumption. now apply Hbody_lookup. }
  assert (Hdevices : R_sail_board_devices sys_final final).
  { apply (scalar_successful_postlude_ticks_board_devices sys_written).
    destruct Hdev as [_ Hsignals]. constructor; [exact Hclint_written|].
    change (R_sail_sig (sys_sig sys) body_out).
    unfold R_sail_sig in *. now rewrite !Hbody_out_lookup by (reflexivity || discriminate). }
  assert (Hfinal_tlb : R_scalar_direct_translation_cache (hart_tlb h_final) final).
  { apply scalar_ram_store_clock_preserves_direct_cache.
    change (R_scalar_direct_translation_cache tlb_data body_out).
    exact Hdata_cache. }
  assert (Hfinal_controls : scalar_board_controls_preserved s final).
  { intros r Hin. unfold final. rewrite (scalar_board_controls_through_clock _ r Hin).
    unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      apply Hbody_out_lookup; reflexivity || discriminate. }
  assert (Hfinal_mip : scalar_mip_software_frame (hart_csr h_final) final).
  { change (scalar_mip_software_frame (bump_counters true cs) final).
    eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq);
      [reflexivity|reflexivity| |].
    - unfold final, sail_mip_raw, r_mip.
      rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
      rewrite Hregister_frame by discriminate.
      unfold body, put_sail_nextpc.
      rewrite register_lookup_set_other, Hframe by (reflexivity || discriminate).
      unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
    - eapply scalar_software_mip_frame_of_boundary; eassumption. }
  assert (Hsingle_final : scalar_source_single_hart sys_final).
  { intros hid Hhid.
    change (<[0%nat := h_final]> (sys_harts sys_written) !! hid = None).
    rewrite lookup_insert_ne by congruence. now apply Hsingle. }
  assert (Hhart0_final : sys_harts sys_final !! 0%nat = Some h_final).
  { change (<[0%nat := h_final]> (sys_harts sys_written) !! 0%nat = Some h_final). apply lookup_insert_eq. }
  assert (Hexecution : scalar_board_macro_execution board step_no sys h s sys_final h_final final).
  { constructor.
    - exact Hschedule.
    - exists false, trace.
      exact Hmacro.
    - intro Hbroad. constructor; try assumption; [reflexivity|].
      exact (scalar_board_sv39_controls_frame s final Hfinal_controls (scalar_boundary_controls _ _ _ Hbroad)). }
  assert (Hwait_final : R_wfi_boundary h_final final) by (apply R_wfi_boundary_active; exact Hwait).
  assert (Hfinal_reservation : R_sail_reservation (hart_reservation h_final) final).
  { unfold R_sail_reservation in *. change (ST.register_lookup sail_reservation_addr_reg final = hart_reservation h).
    unfold final. rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    now rewrite Hbody_out_lookup by (reflexivity || discriminate). }
  assert (Hfinal_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final = Z_to_bv 64 0).
  { unfold final. rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    now rewrite Hbody_out_lookup by (reflexivity || discriminate). }
  assert (Hicache_final : icache_byte_matches_ram (sys_ram sys_final) (hart_icache h_final)).
  { change (icache_byte_matches_ram ram' ic).
    destruct Hcache_write as [Hpost | Hdisjoint]; [exact Hpost|].
    intros addr byte Hhit. unfold ram'.
    assert (Hlength : Z.of_nat (length high_bytes) = 4).
    { unfold high_bytes, w. rewrite length_skipn, length_word_to_le_bytes. reflexivity. }
    rewrite mem_write_bytes_frame.
    - exact (Hicache addr byte Hhit).
    - rewrite Hlength. unfold sail_physical_byte_range in Hrange_high.
      apply bool_decide_eq_true_1 in Hrange_high. clear - Hrange_high.
      change (0x80000000 <= bv_unsigned pa_high /\ bv_unsigned pa_high + 4 <= 0x100000000) in Hrange_high.
      change (bv_unsigned pa_high + 4 < 18446744073709551616). lia.
    - rewrite Hlength. exact (Hdisjoint addr byte Hhit). }
  exists final, trace. cbv zeta.
  split; [exact Heffect|]. split.
  { pose proof (sail_board_ram_traffic_projects_empty 0x80000000 fetch_bus Hrange) as Hfetch_mmio.
    assert (Hdrain_range : Forall
      (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) (scalar_drain_txns buffer)).
    { eapply Forall_impl; [|exact Hdrain_requests]. intros t Hreq. exact (proj1 Hreq). }
    pose proof (sail_board_ram_traffic_projects_empty 0x80000000 _ Hdrain_range) as Hdrain_mmio.
    change (board_mmio_trace board fetch_bus = []) in Hfetch_mmio.
    change (board_mmio_trace board (scalar_drain_txns buffer) = []) in Hdrain_mmio.
    change (board_mmio_trace board ((fetch_bus ++ data_trace) ++ scalar_drain_txns buffer) = [txn]).
    transitivity (board_mmio_trace board (fetch_bus ++ data_trace) ++
      board_mmio_trace board (scalar_drain_txns buffer)).
    - exact (board_mmio_trace_app board (fetch_bus ++ data_trace) (scalar_drain_txns buffer)).
    - assert (Hfetch_data : board_mmio_trace board (fetch_bus ++ data_trace) = [txn]).
      { exact (eq_trans (board_mmio_trace_app board fetch_bus data_trace)
          (f_equal2 (@app BusTxn) Hfetch_mmio Hproject)). }
      exact (eq_trans (f_equal2 (@app BusTxn) Hfetch_data Hdrain_mmio)
        (app_nil_r [txn])). }
  split; [exact Hlabel|]. split; [exact Hmacro|]. split; [exact Houtcome|].
  split; [exact (scalar_board_clocked_macro_from_controls _ _ _ _ _ _ _ _ Hexecution Hfinal_controls)|].
  split; [|exact (conj Hicache_final Hfinal_controls)].
  constructor; try assumption.
  - reflexivity.
  - eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hfinal_controls.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    clear - Hin. destruct Hin as [<-|[<-|[<-|[<-|[]]]]].
    + left. reflexivity.
    + right. left. reflexivity.
    + right. right. right. right. right. right. left. reflexivity.
    + right. right. right. right. right. left. reflexivity.
  - exact (scalar_board_clock_filters_preserved s final Hfinal_controls Hzero).
  - exact (scalar_board_silent_schedule_preserves_misa board sys sys_final Hschedule Hmisa).
Qed.

Theorem scalar_exact_board_clint_translated_first_store_ram_high_from_fetch `{FloatOps}
    sys h s step_no (imm : mword 12) (rs1 rs2 : reg_id) tlb ic fetch_bus fetched tf
    (va pa pa_high : paddr) second walk_low walk_high tlb_mid tlb_data :
  let w := W8 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let h_read := set_icache (set_tlb h tlb) ic in
  let value := read_xreg h rs2 in
  let raw := encode_store w imm rs1 rs2 in
  let payload := le_bytes_to_word64 (firstn 4 (firstn 4 (word_to_le_bytes w value))) in
  let txn := (BusStore pa W4 payload, BusOk (Z_to_bv 64 0)) in
  let written := ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge.scalar_clint_accepted_low_written
    sys payload in
  let high_bytes := skipn 4 (word_to_le_bytes w value) in
  let buffer := sbuf_enqueue_bytes_aux pa_high high_bytes in
  let ram' := mem_write_bytes ram pa_high high_bytes in
  let mem' := mkSailPhysicalMemory (sys_rom sys) ram' in
  let h_body := set_sbuf (set_icache (set_tlb h tlb_data) ic) [] in
  let h_pending := retire_to (set_sbuf h_body buffer) (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf h_pending [] in
  let data_trace := walk_low ++ txn :: walk_high in
  let trace_bus := (fetch_bus ++ data_trace) ++ scalar_drain_txns buffer in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) ram fetch_bus
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched tf ->
  icache_byte_matches_ram ram (hart_icache h) ->
  va = bv_add (read_xreg h rs1) (sext64 imm) ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_pmm_disabled s eff ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb (hart_priv h) AccStore va walk_low (TransOk pa tlb_mid) ->
  scalar_uniform_width pa 4%nat = W4 ->
  scalar_clint_window pa 4 ->
  ~ scalar_clint_native_register_rejected pa W4 ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  translate_addr_direct cfg cs tlb_mid (hart_priv h) AccStore (fst second) walk_high (TransOk pa_high tlb_data) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa_high 4 pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high 4 = true ->
  (icache_byte_matches_ram ram' ic \/
   (forall addr byte, ic !! addr = Some byte ->
    bv_unsigned addr < bv_unsigned pa_high \/ bv_unsigned pa_high + 4 <= bv_unsigned addr)) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low ram ram ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high ram ram ->
  exists final trace,
    let sys_committed := scalar_source_board_ram written ram' in
    let sys_final := scalar_source_board_tick (scalar_source_board h_final written ram') in
    scalar_exact_board_timer_effect sys txn written /\
    board_mmio_trace board trace_bus = [txn] /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime (bus_route_step board (MasterHart 0))
      h sys (mkHartMacroObservation HRetired trace_bus) h_final sys_committed /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem' trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache h_final) /\
    scalar_board_controls_preserved s final.
Proof.
  intros w irqs mtime ram mem s_irq sampled cs eff h_read value raw payload txn written high_bytes buffer ram' mem' h_body h_pending h_final data_trace trace_bus
    Hboundary Hwait Hnone Hmatch Hcoherent Hva Hstatus Hprofile Hsatp Hpmm0 Hlegal
    Halign Hactive_paging Hplan Hsource_low Hwidth Hwindow Haccept Hallow
    Hsource_high Hallow_high Hrange_high Hcache_write Hwalk_low Hwalk_high.
  eapply (scalar_exact_board_clint_translated_first_store_ram_high_from_fetch_dispatch
    sys h s step_no imm rs1 rs2 4 raw (decode32 raw) (ST.F_Base raw) tlb ic fetch_bus fetched tf
    va pa pa_high second walk_low walk_high tlb_mid tlb_data Hboundary Hwait Hnone Hmatch ltac:(unfold raw; apply vm_decode_store)
    Hcoherent Hva Hstatus Hprofile Hsatp Hpmm0 Hlegal Halign Hactive_paging Hplan Hsource_low Hwidth Hwindow Haccept Hallow
    Hsource_high Hallow_high Hrange_high Hcache_write Hwalk_low Hwalk_high).
  intros body_out td tre texec Hdispatch Hreenter Hlanding Hexec.
  destruct Hmatch as (_ & _ & _ & Hfetch & _).
  destruct (sail_run_hart_active_scalar_store board sampled mem fetched mem body_out mem'
    step_no w imm rs1 rs2 false td tre tf texec Hdispatch Hreenter Hfetch Hlanding Hexec)
    as (tbody & Hactive).
  eexists _, tbody. exact Hactive.
Qed.
