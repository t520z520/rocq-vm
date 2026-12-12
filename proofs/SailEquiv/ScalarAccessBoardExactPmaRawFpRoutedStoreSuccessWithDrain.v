(** * Exact observed replay of base floating-point stores with routed writes *)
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
  ScalarAccessBoardClintMacroSchedule ScalarAccessBoardExactPmaRoutedWrittenRetirementWithDrainFinish
  BoardMmioTrace
  ScalarAccessFpStoreExecution ScalarAccessExecuteStore ScalarAccessStoreMacro
  ScalarAccessRetiredState CsrMacroMcountinhibit.

From RocqVM.ISA Require Import PMP.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary ScalarAccessBoardExactPmaFpAlignedLoadSource.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFpTranslatedClintStoreRoute
  ScalarAccessBoardClintHartFrame ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaBareDeviceStoreWidth ScalarAccessBoardExactPmaTimerOutcome.
From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveRvcInversion
  ScalarAccessFetchDataFrame SailRunDeterminism JumpAlignment ScalarAccessSampledActiveInversion.
Import ListNotations.

From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveBaseInversion ScalarAccessRawFpMemoryEncoding.

Theorem scalar_exact_board_raw_fp_store_from_routed_success_with_drain `{FloatOps}
    sys h s step_no (raw : bv 32) fmt routed data_txns buffer ram_final
    tlb1 ic1 tlb2 fetch_txns fetched t_fetch waiting final final_mem trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let rs := bv_extract 15 5 raw in
  let src := bv_extract 20 5 raw in
  let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
  let w := scalar_fp_access_width fmt in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  bv_extract 0 7 raw = Z_to_bv 7 0x27 ->
  bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt ->
  fp_enabled cs = true ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk 4 raw (decode32 raw) tlb1 ic1) (ST.F_Base raw) tlb1 fetched t_fetch ->
  sys_harts routed = sys_harts sys ->
  sys_rom routed = sys_rom sys ->
  bus_txns_step bus (scalar_drain_txns buffer) (sys_ram routed) ram_final ->
  (forall entry,
    R_hart (set_icache (set_tlb h tlb1) ic1) entry ->
    R_scalar_direct_translation_cache tlb1 entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    R_sail_board_devices sys entry ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa entry))
      (MachineWord.N_to_word 1 1) = true ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    (forall r, r <> sail_tlb_reg ->
      ST.register_beq r sail_nextpc_reg = false ->
      ST.register_beq r sail_minstret_increment_reg = false ->
      ST.register_beq r r_mip = false ->
      ST.register_lookup r entry = ST.register_lookup r s) ->
    exists body t_exec,
      store_scalar_using translate_addr_direct cfg cs priv [] tlb1 va w
        (word_to_le_bytes w (read_freg h src))
        data_txns (StoreOk buffer tlb2) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) data_txns sys routed /\
      sail_run handle (Sail.execute (scalar_sail_fp_store fmt imm rs src))
        (entry, mem) Sail.RETIRE_SUCCESS
        (body, mkSailPhysicalMemory rom ram_final) t_exec /\
      R_hart (set_icache (set_tlb h tlb2) ic1) body /\
      R_scalar_direct_translation_cache tlb2 body /\
      R_sail_board_devices routed body /\
      (forall r, r <> sail_tlb_reg -> r <> r_msip -> r <> r_mtimecmp ->
        r <> r_mtime -> r <> ST.R_bitvector_1 ST.sig_msip ->
        r <> ST.R_bitvector_1 ST.sig_meip -> r <> ST.R_bitvector_1 ST.sig_seip ->
        r <> ST.R_bitvector_1 ST.sig_ssip ->
        ST.register_lookup r body = ST.register_lookup r entry)) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  let txns := fetch_txns ++ data_txns in
  let pending := retire_to (set_sbuf (set_icache (set_tlb h tlb2) ic1) buffer) (bv_add_Z (hart_pc h) 4) in
  let retired := set_sbuf pending [] in
  let post := scalar_source_board_ram routed ram_final in
  let sys_final := scalar_source_board_tick (scalar_source_board retired post ram_final) in
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime (bus_route_step board (MasterHart 0))
    h sys (mkHartMacroObservation HRetired (txns ++ scalar_drain_txns buffer)) retired post /\
  waiting = false /\ final_mem = mkSailPhysicalMemory rom ram_final /\
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired /\
  scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
  R_scalar_exact_board_boundary 0x80000000 sys_final retired final /\
  scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff rs src imm w va Hopcode Hwidth
    Hfp Hboundary Hwait Hnone Hmatched Hpost_harts Hpost_rom Hdrain Hcallback Hrun txns pending retired post sys_final.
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
  rewrite (scalar_decode_raw_fp_store raw fmt Hopcode Hwidth) in Hsource_fetch.
  set (entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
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
  destruct (scalar_fetch_data_hart_frame_at 4 h s_irq fetched entry tlb1 ic1 Hirq_rel Hfetch_frame
    (fun r _ => eq_refl)) as (Hentry_hart & Hlanding & Hpostfetch & Hnext & Hentry_data_frame).
  destruct (scalar_counter_gates_after_fetch_data cs s_irq entry
    (R_hart_counter_inhibit _ _ Hirq_rel) Hcycle Hretire Hentry_data_frame)
    as (Hentry_cycle & Hentry_retire).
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
  destruct (Hcallback entry Hpostfetch Hentry_cache Hentry_controls Hentry_devices
    HS_entry Hentry_hartid Hentry_lookup)
    as (body & t_exec & Hstore & Hdata_route & Hexec & Hwrite_related & Htranslated_cache & Hbody_devices & Hframe).
  pose proof (R_hart_active _ _ Hwrite_related Hwait) as Hbody_active.
  pose proof (R_hart_no_trigger_index _ _ Hwrite_related) as Htrigger.
  set (sampled := sample_retirement_state s_irq).
  assert (Hsample_active :
    ST.register_lookup SailPostlude.sail_hart_state_reg sampled = ST.HART_ACTIVE tt).
  { unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (sail_macro_sampled_active_inversion board step_no false (fun _ => true)
    s mem s_irq waiting final final_mem trace t_update Hupdate Hsample_active Hrun)
    as (observed & (executed, executed_mem) & t_active & Hactive).
  assert (Hfetched_misa : ST.register_lookup SailPostlude.sail_misa_reg fetched =
    ST.register_lookup SailPostlude.sail_misa_reg s).
  { rewrite Hfetch_frame by discriminate.
    rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  assert (HF :
    @eq_vec 1 (Sail._get_Misa_F (ST.register_lookup SailPostlude.sail_misa_reg fetched)) ('b"1") = true).
  { rewrite Hfetched_misa.
    change (@eq_vec 1 (Sail._get_Misa_F (ST.register_lookup sail_r_misa s)) ('b"1") = true).
    rewrite Hmisa_reg. reflexivity. }
  assert (HD :
    @eq_vec 1 (Sail._get_Misa_D (ST.register_lookup SailPostlude.sail_misa_reg fetched)) ('b"1") = true).
  { rewrite Hfetched_misa.
    change (@eq_vec 1 (Sail._get_Misa_D (ST.register_lookup sail_r_misa s)) ('b"1") = true).
    rewrite Hmisa_reg. reflexivity. }
  pose proof (R_hart_frame_tlb _ _ _ (R_hart_sample_retirement h s_irq Hirq_rel) Hfetch_frame)
    as Hfetched_hart.
  destruct (scalar_sail_decode_fp_store_on_board board mem h fetched raw fmt Hfetched_hart
    Hfp HF (fun _ => HD) Hopcode Hwidth) as (t_decode & Hdecode).
  set (instruction := scalar_sail_fp_store fmt imm rs src).
  destruct (sail_run_hart_active_matched_base_execution_inversion board step_no
    sampled mem fetched mem fetched mem raw instruction false t_irq [] t_fetch t_decode
    observed (executed, executed_mem) t_active Hirq Hreenter Hsail_fetch Hdecode Hlanding Hactive)
    as (executed_body & result & t_actual & Hactual & Hexit).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hexec)
    as (Hresult & Hstate & _).
  subst result. destruct Hexit as [Hobserved Hactive_final].
  subst observed. rewrite Hstate in Hactive_final.
  inversion Hactive_final; subst executed executed_mem.
  destruct (sail_scalar_retired_macro_inversion board step_no false s mem s_irq
    body (mkSailPhysicalMemory rom ram_final) final final_mem waiting _ t_update t_active trace Hupdate
    (R_hart_active h s Hrel Hwait) Hirq_active Hactive Hbody_active Htrigger Hrun)
    as (Hwaiting' & Hfinal & Hmem & Hobserved).
  pose proof (scalar_sail_board_ram_trace_routes 0x80000000 fetch_txns sys ram Hsingle
    ltac:(eapply scalar_successful_ram_transactions_routable; eassumption) Hfetch_bus) as Hfetch_route.
  replace (scalar_source_board_ram sys ram) with sys in Hfetch_route by (unfold ram; destruct sys; reflexivity).
  assert (Hstep : hart_step_direct_labeled cfg irqs mtime h (HRetired, HBus txns) pending).
  { unfold txns, pending.
    eapply StepUsing_FP_Store with (fw := fmt); try eassumption.
    rewrite Hempty. exact Hstore. }
  assert (Hbus : bus_txns_step (bus_route_step board (MasterHart 0)) txns sys routed).
  { unfold txns. eapply bus_txns_step_append; eassumption. }
  assert (Hdrain_bus : bus_txns_step (bus_route_step board (MasterHart 0))
    (scalar_drain_txns buffer) routed post).
  { eapply scalar_sail_board_ram_trace_routes.
    - intros hid Hhid. rewrite Hpost_harts. now apply Hsingle.
    - eapply scalar_successful_ram_transactions_routable.
      + apply scalar_drain_trace_succeeds.
      + exact Hdrain.
    - exact Hdrain. }
  assert (Hsource :
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime (bus_route_step board (MasterHart 0))
      h sys (mkHartMacroObservation HRetired (txns ++ scalar_drain_txns buffer)) retired post).
  { change (hart_labeled_macro_step translate_addr_direct cfg irqs mtime
      (bus_route_step board (MasterHart 0)) h sys
      (mkHartMacroObservation HRetired (txns ++ scalar_drain_txns (hart_sbuf pending)))
      (set_sbuf pending []) post).
    exact (LabeledMacro translate_addr_direct cfg irqs mtime _ h sys
      HRetired (HBus txns) pending routed post
      Hempty (LabeledBoundaryBus _ _ _ _ _ _ _ _ Hstep) Hbus Hdrain_bus). }
  assert (Hretire_clean : retired =
    retire_to (set_icache (set_tlb h tlb2) ic1) (bv_add_Z (hart_pc h) 4)).
  { unfold retired, pending. destruct h; cbn in Hempty |- *; now subst. }
  assert (Hrelated : R_hart retired final).
  { rewrite Hfinal, Hretire_clean.
    assert (Hnext_body : sail_nextpc body = bv_add_Z (hart_pc h) 4).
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
  { rewrite Hfinal. exact (scalar_successful_postlude_ticks_board_devices routed body _ _ _ Hbody_devices). }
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
  assert (Hsource_step : hart_step_direct cfg irqs mtime h (HBus txns) pending).
  { exact (hart_step_outcome_erase translate_addr_direct cfg irqs mtime h
      (HRetired, HBus txns) pending Hstep). }
  pose proof (scalar_exact_board_routed_written_retirement_with_drain_finish sys routed h s step_no pending txns
    ram_final final trace Hboundary_initial Hpost_harts Hpost_rom Hwait Hsource_step Hbus Hdrain Hrelated Hclock_cache
    Hfinal_mip Hfinal_controls Hdevices Hreservation_final Hmhartid_final Hrun) as [Hclocked Hexact].
  exact (conj Hsource (conj Hwaiting' (conj Hmem
    (conj Hobserved (conj Hclocked (conj Hexact Hfinal_controls)))))).
Qed.
