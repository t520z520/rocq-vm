(** * Match a bare-address C.SW that writes a SIG register *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv FenceEquiv PCBridge ClockBridge
  SailIrqUpdate IrqEquivTimerProfile ScalarAccessUpdateMip SailBoardInputs
  ScalarAccessSampledNoIrq ScalarAccessPointerMask ScalarAccessDirectTranslationCache
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaFetch
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardControls ScalarAccessBoardTraceRegisterFrame ScalarAccessBoardTranslationProfile
  ScalarAccessBoardExactPmaFpAlignedLoadAgreement ScalarAccessBoardExactPmaFpAlignedLoadBody
  ScalarAccessFpLoadExecution ScalarAccessFpLoadDecode ScalarAccessRawFpMemoryEncoding
  ScalarAccessAlignedLoadFrameMacro ScalarAccessCounterGates ScalarAccessAlignedVirtualLoad
  ScalarAccessBoardExactPmaLoadErrorOrigin PrivEquiv_MretSretMacro ScalarAccessMacroObservation ActiveOpImm RamChunks BoundaryOutcomeAgreement SeqMacroOutcome.

From RocqVM.ISA Require Import Decode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardCachePostlude IrqEquivUpdateFull MemComposition ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardClockProfile ScalarAccessBoardMisaProfile.
From RocqVM.ISA Require Import Decode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaLoadBoardFinish ScalarAccessBoardSoftwareMip
  ScalarAccessBoardExactPmaFetchReplay.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamRetirementFinish
  ScalarAccessFpSignState FloatEquiv_Freg FloatEquiv_Dirty TryStepSuccess
  ScalarAccessBoardBoundary ScalarAccessBoardPostlude XRegBridge LrScEquiv SigEquiv IrqEquivSourceMipBridge ScalarAccessBoardScalarSetup.
Open Scope Z_scope.
From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveLoad ScalarAccessRetiredMacroInversion ScalarAccessBoardExactPmaDataWalkRouteTotal
  ScalarAccessBoardCachePostlude ScalarAccessBoardPostlude ClintEquiv_Profile
  ScalarAccessBoardClintMacroSchedule ScalarAccessBoardExactPmaRoutedRetirementFinish
  ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaIntegerBareSigPlatformStoreBody
  ScalarAccessBoardExactPmaIntegerBareSigVersionStoreBody
  BoardMmioTrace
  ScalarAccessFpStoreExecution ScalarAccessExecuteStore ScalarAccessStoreMacro
  ScalarAccessRetiredState CsrMacroMcountinhibit.

From RocqVM.ISA Require Import PMP.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary ScalarAccessBoardExactPmaFpAlignedLoadSource.
Import ListNotations.
#[local] Existing Instance SailFloatOps.

From RocqVMProofs.SailEquiv Require Import JumpAlignment ScalarAccessActiveRvc ScalarAccessRvcOrdinaryStoreDecode ScalarAccessFetchDataFrame CompressedBareSigStoreBody.

Theorem scalar_exact_board_compressed_bare_sig_store_reflects
    sys h s step_no (half : word16) (pa : paddr) sig
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let w := W4 in
  let encoding := rvc_ordinary_store_encoding half in
  let rs := rvc_store_base encoding in
  let src := rvc_store_data_register encoding in
  let imm := rvc_store_offset encoding in
  let txn := (BusStore pa W4 (zext64 (scalar_store_payload W4 (read_xreg h src))), BusOk (Z_to_bv 64 0))
  in
  let post := BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
    (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys)
    sig in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  rvc_ordinary_store_bits half -> rvc_store_width encoding = W4 ->
  ((pa = scalar_board_sig_platform_write_pa_focused /\
    sail_sig_platform_write (sys_sig sys) (zext64 (scalar_store_payload W4 (read_xreg h src))) = Some sig) \/
   (pa = scalar_board_sig_version_write_pa_focused /\ sig = sys_sig sys)) ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1) (ST.F_RVC half) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  va = pa ->
  icache_byte_matches_ram ram (hart_icache h) ->
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  let txns := fetch_txns ++ [txn] in
  let retired := retire_to (set_icache (set_tlb h tlb1) ic1) (bv_add_Z (hart_pc h) 2) in
  let sys_final := scalar_source_board_tick (scalar_source_board retired post ram) in
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime (bus_route_step board (MasterHart 0))
    h sys (mkHartMacroObservation HRetired txns) retired post /\
  board_mmio_trace board txns = [txn] /\
  waiting = false /\ final_mem = mem /\
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired /\
  scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
  R_scalar_exact_board_boundary 0x80000000 sys_final retired final /\
  scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram handle mem cs priv eff w encoding rs src imm txn post va Hform Hwidth Hroute_kind Hboundary
    Hwait Hnone Hmatched Hpaging Hsatp Hstatus Hlegal Hpmm Hva Hcoherent Hbare Hallow Hrun
    txns retired sys_final.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa_reg.
  pose proof Hboundary as Hboundary_initial.
  destruct Hboundary as [Hsingle Hhart0 Hempty Hrel Hdev Hinitial_cache Hcontrols
    Hsoftware Hwaiting Hreservation Hzero Hmisa Hmhartid].
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true) by (rewrite Hmisa_reg; reflexivity).
  set (s_irq := sail_mip_before_callback s).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (t_update & Hupdate & Hirq_rel & Hmip & Hmask).
  destruct Hmatched as (Hsource_fetch & Hfetch_bus & _ & Hsail_fetch
    & Hfetched & Hfetched_cache & Hfetch_frame).
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _ Hsource_fetch Hfetch_bus)
    as Hsafe_fetch.
  assert (HC : sail_misa_c_enabled fetched).
  { change (Sail._get_Misa_C (ST.register_lookup SailPostlude.sail_misa_reg fetched) =
      Z_to_bv 1 1).
    change (ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa) in Hmisa_reg.
    rewrite Hfetch_frame by (discriminate || reflexivity).
    rewrite sample_retirement_lookup_other by reflexivity.
    rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity.
    rewrite Hmisa_reg. apply bv_eq. reflexivity. }
  destruct (rvc_ordinary_store_decode_execute_agrees reject_effects fetched half Hform HC)
    as (Hsource_decode & Hdecode_run & Hredirect).
  fold encoding in Hredirect, Hsource_decode. rewrite Hwidth in Hredirect, Hsource_decode.
  change (decode16 half = Some (I_Store W4 rs src (sext64 imm))) in Hsource_decode.
  rewrite Hsource_decode in Hsource_fetch.
  set (entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2)).
  assert (Hentry_cache : R_scalar_direct_translation_cache tlb1 entry).
  { apply (scalar_direct_cache_lookup_frame tlb1 fetched); [|exact Hfetched_cache].
    unfold entry, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hentry_lookup : forall r, r <> sail_tlb_reg ->
    ST.register_beq r sail_nextpc_reg = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r entry = ST.register_lookup r s).
  { intros r Htlb Hpc Hinc Hreg. unfold entry, put_sail_nextpc.
    rewrite register_lookup_set_other, Hfetch_frame by assumption.
    rewrite sample_retirement_lookup_other by exact Hinc.
    unfold s_irq. now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (Hentry_frame : scalar_board_controls_preserved s entry).
  { intros r Hin. unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      apply Hentry_lookup; reflexivity || discriminate. }
  assert (Hentry_controls : scalar_exact_board_sv39_controls 0x80000000 entry).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hentry_frame.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto. }
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq))
    (MachineWord.N_to_word 1 1) = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hnone) as (t_irq & Hirq).
  assert (Hreenter : sail_run handle
    (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg (sample_retirement_state s_irq)))
    (sample_retirement_state s_irq, mem) false (sample_retirement_state s_irq, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  assert (Hzero_irq : scalar_board_clock_filters_clear s_irq).
  { destruct Hzero as [Hcy Hir]. split; unfold s_irq;
    rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear s_irq (ST.register_lookup sail_priv_reg s_irq) Hzero_irq)
    as (Hcycle & Hretire).
  destruct (scalar_fetch_data_hart_frame_at 2 h s_irq fetched entry tlb1 ic1 Hirq_rel Hfetch_frame
    (fun r _ => eq_refl)) as (Hentry_hart & Hlanding & Hpostfetch & Hnext & Hentry_data_frame).
  destruct (scalar_counter_gates_after_fetch_data cs s_irq entry
    (R_hart_counter_inhibit _ _ Hirq_rel) Hcycle Hretire Hentry_data_frame)
    as (Hentry_cycle & Hentry_retire).
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_frame Hpmm) as Hentry_pmm.
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hirq_active.
  assert (HS_entry : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa entry))
    (MachineWord.N_to_word 1 1) = true).
  { rewrite Hentry_lookup by (reflexivity || discriminate). exact HS. }
  assert (Hentry_hartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0).
  { rewrite Hentry_lookup by (reflexivity || discriminate). exact Hmhartid. }
  assert (Hentry_devices : R_sail_board_devices sys entry).
  { destruct Hdev as [[Hmsip Hcmp Htime] Hsignals]. constructor.
    - constructor; rewrite Hentry_lookup by (reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. now rewrite !Hentry_lookup by (reflexivity || discriminate). }
  assert (Hbody : exists written trace,
      sail_run handle (Sail.execute_STORE imm (ST.Regidx src) (ST.Regidx rs) 4)
        (entry, mem) Sail.RETIRE_SUCCESS (written, mem) trace /\
      R_hart (set_tlb (set_icache (set_tlb h tlb1) ic1) tlb1) written /\
      R_sail_board_devices post written /\
      R_scalar_direct_translation_cache tlb1 written /\
      (forall r, r <> sail_tlb_reg ->
        r <> ST.R_bitvector_1 ST.sig_ssip -> r <> ST.R_bitvector_1 ST.sig_msip ->
        r <> ST.R_bitvector_1 ST.sig_seip -> r <> ST.R_bitvector_1 ST.sig_meip ->
        ST.register_lookup r written = ST.register_lookup r entry) /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb1 va W4 (word_to_le_bytes W4 (read_xreg h src))
        [txn] (StoreOk [] tlb1) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys post /\
      board_mmio_trace board [txn] = [txn]).
  { subst pa. exact (scalar_exact_board_compressed_bare_aligned_sig_store_execution_body
      (set_icache (set_tlb h tlb1) ic1) sys half sig entry Hform Hwidth Hroute_kind
      Hbare Hallow Hsingle Hpaging Hsatp Hstatus Hlegal Hpostfetch Hentry_devices
      Hentry_cache HS_entry Hentry_pmm Hentry_hartid Hentry_controls). }
  destruct Hbody as (body & t_exec & Hexec & Hwrite_related & Hbody_devices &
    Htranslated_cache & Hframe & Hstore & Hdata_route & Hdevice_projection).
  change (R_hart (set_icache (set_tlb h tlb1) ic1) body) in Hwrite_related.
  pose proof (R_hart_active _ _ Hwrite_related Hwait) as Hbody_active.
  pose proof (R_hart_no_trigger_index _ _ Hwrite_related) as Htrigger.
  destruct (sail_scalar_run_hart_active_rvc_redirect board mem
    (sample_retirement_state s_irq) fetched step_no half (rvc_store_instruction encoding)
    (ST.STORE (imm, ST.Regidx src, ST.Regidx rs, 4)) Sail.RETIRE_SUCCESS body false
    t_irq [] t_fetch t_exec HC Hdecode_run Hredirect Hirq Hreenter Hsail_fetch Hlanding Hexec)
    as (t_active & Hactive).
  destruct (sail_scalar_retired_macro_inversion board step_no false s mem s_irq
    body mem final final_mem waiting _ t_update t_active trace Hupdate
    (R_hart_active h s Hrel Hwait) Hirq_active Hactive Hbody_active Htrigger Hrun)
    as (Hwaiting' & Hfinal & Hmem & Hobserved).
  pose proof (scalar_sail_board_ram_trace_routes 0x80000000 fetch_txns sys ram Hsingle
    ltac:(eapply scalar_successful_ram_transactions_routable; eassumption) Hfetch_bus) as Hfetch_route.
  replace (scalar_source_board_ram sys ram) with sys in Hfetch_route by (unfold ram; destruct sys; reflexivity).
  assert (Hstep : hart_step_direct_labeled cfg irqs mtime h (HRetired, HBus txns) retired).
  { unfold txns, retired.
    rewrite <- (set_sbuf_nil_of_empty (set_icache (set_tlb h tlb1) ic1) Hempty).
    eapply StepUsing_Store with (w := W4); try eassumption.
    rewrite Hempty. exact Hstore. }
  assert (Hbus : bus_txns_step (bus_route_step board (MasterHart 0)) txns sys post).
  { unfold txns. eapply bus_txns_step_append; eassumption. }
  assert (Hsource :
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime (bus_route_step board (MasterHart 0))
      h sys (mkHartMacroObservation HRetired txns) retired post).
  { pose proof (LabeledMacro translate_addr_direct cfg irqs mtime _ h sys
      HRetired (HBus txns) retired post post
      Hempty (LabeledBoundaryBus _ _ _ _ _ _ _ _ Hstep) Hbus) as Hmacro.
    assert (Hretired : hart_sbuf retired = []) by exact Hempty.
    rewrite Hretired in Hmacro. cbn in Hmacro.
    specialize (Hmacro (BusTxns_Nil (bus_route_step board (MasterHart 0)) post)).
    rewrite app_nil_r, (set_sbuf_nil_of_empty retired Hretired) in Hmacro.
    exact Hmacro. }
  assert (Hproject : board_mmio_trace board txns = [txn]).
  { assert (Hrange : Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) fetch_txns).
    { eapply Forall_impl; [|eapply scalar_successful_ram_transactions_routable; eassumption].
      intros t Hreq. exact (proj1 Hreq). }
    pose proof (sail_board_ram_traffic_projects_empty 0x80000000 fetch_txns Hrange) as Hfetch_project.
    change (board_mmio_trace board fetch_txns = []) in Hfetch_project.
    unfold txns. rewrite board_mmio_trace_app, Hfetch_project.
    exact Hdevice_projection. }
  assert (Hrelated : R_hart retired final).
  { rewrite Hfinal. unfold retired.
    assert (Hnext_body : sail_nextpc body = bv_add_Z (hart_pc h) 2).
    { unfold sail_nextpc in *. now rewrite Hframe by discriminate. }
    rewrite <- Hnext_body.
    apply scalar_retire_to_hart_agrees; [exact Hwrite_related | | |exact Htrigger].
    - unfold clock_gate in *. rewrite !Hframe by discriminate. exact Hentry_cycle.
    - rewrite Hframe by discriminate. exact Hentry_retire. }
  assert (Hclock_cache : R_scalar_direct_translation_cache (hart_tlb retired) final).
  { rewrite Hfinal. now apply scalar_ram_store_clock_preserves_direct_cache. }
  assert (Hfinal_controls : scalar_board_controls_preserved s final).
  { intros r Hin. rewrite Hfinal, (scalar_board_controls_through_clock _ r Hin).
    rewrite Hframe by (unfold scalar_board_control_registers in Hin; cbn [In] in Hin;
      repeat destruct Hin as [<-|Hin]; try contradiction; discriminate).
    now apply Hentry_frame. }
  assert (Hdevices : R_sail_board_devices sys_final final).
  { rewrite Hfinal. exact (scalar_successful_postlude_ticks_board_devices post body _ _ _ Hbody_devices). }
  assert (Hfinal_mip : scalar_mip_software_frame (hart_csr retired) final).
  { eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq);
      [reflexivity|reflexivity| |exact (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask)].
    unfold sail_mip_raw, r_mip. rewrite Hfinal, tick_clock_lookup_other,
      successful_try_step_state_lookup_other by reflexivity.
    unfold entry, put_sail_nextpc in Hframe.
    rewrite Hframe, register_lookup_set_other, Hfetch_frame,
      sample_retirement_lookup_other by (reflexivity || discriminate).
    reflexivity. }
  assert (Hreservation_final : R_sail_reservation (hart_reservation retired) final).
  { unfold R_sail_reservation in *. change (hart_reservation retired) with (hart_reservation h).
    rewrite Hfinal, tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    now rewrite Hframe, Hentry_lookup by (reflexivity || discriminate). }
  assert (Hmhartid_final : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final = Z_to_bv 64 0).
  { rewrite Hfinal, tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    now rewrite Hframe, Hentry_lookup by (reflexivity || discriminate). }
  rewrite Hwaiting', Hmem in Hrun.
  assert (Hsource_step : hart_step_direct cfg irqs mtime h (HBus txns) retired).
  { exact (hart_step_outcome_erase translate_addr_direct cfg irqs mtime h
      (HRetired, HBus txns) retired Hstep). }
  pose proof (scalar_exact_board_routed_retirement_finish sys post h s step_no retired txns
    final trace Hboundary_initial eq_refl eq_refl eq_refl Hwait Hsource_step Hbus Hrelated Hclock_cache
    Hfinal_mip Hfinal_controls Hdevices Hreservation_final Hmhartid_final Hrun) as [Hclocked Hexact].
  exact (conj Hsource (conj Hproject (conj Hwaiting' (conj Hmem
    (conj Hobserved (conj Hclocked (conj Hexact Hfinal_controls))))))).
Qed.
