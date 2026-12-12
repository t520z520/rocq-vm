(** * Match a retired floating load against a routed data-read body *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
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
  ScalarAccessBoardClintMacroSchedule ScalarAccessBoardExactPmaRoutedRetirementFinish
  ScalarAccessBoardExactPmaTranslatedRangePairLoadBody ScalarAccessBoardExactPmaFpSplitLoadBody
  ScalarAccessVirtualEntry PmpEquiv
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessSourceFpLoadRetirement BoardMmioTrace.

From RocqVM.ISA Require Import PMP.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary ScalarAccessBoardExactPmaFpAlignedLoadSource.
From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveRvc ScalarAccessFetchDataFrame
  ScalarAccessRvcFpDoublewordMemoryDecode ScalarAccessRvcStackWordMemoryDecode JumpAlignment.
Import ListNotations.

Local Ltac fp_load_fixed_register rd :=
  first [reflexivity |
    let Hr := fresh "Hfreg" in
    pose proof (sail_freg_num_range rd) as Hr;
    cbn [ST.register_beq ST.register_bitvector_64_beq];
    apply Z.eqb_neq;
    cbn [ST.num_of_register_bitvector_64] in *; lia].

Theorem scalar_exact_board_observed_translated_routed_fp_load_reflects_at `{FloatOps}
    sys h s step_no raw ilen fetched_form fmt imm rs rd
    tlb1 ic1 tlb2 matches fetch_txns fetched t_fetch waiting final final_mem trace :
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
  let eff := effective_priv cs priv AccLoad in
  let w := scalar_fp_access_width fmt in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  fp_enabled cs = true ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk ilen raw (Some (I_FLoad fmt rd rs (sext64 imm))) tlb1 ic1) fetched_form tlb1 fetched t_fetch ->
  (forall sampled body t_irq t_exec,
    R_hart h fetched ->
    ST.register_lookup SailPostlude.sail_misa_reg fetched = rva20s64_misa ->
    ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
    sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) None (sampled, mem) t_irq ->
    sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) false (sampled, mem) [] ->
    sail_run handle (Sail.fetch tt) (sampled, mem) fetched_form (fetched, mem) t_fetch ->
    sail_run handle (Sail.execute (scalar_sail_fp_load fmt imm rs rd))
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) ilen), mem)
      Sail.RETIRE_SUCCESS (body, mem) t_exec ->
    exists info tr, sail_run handle (Sail.run_hart_active step_no)
      (sampled, mem) (ST.Step_Execute (Sail.RETIRE_SUCCESS, info)) (body, mem) tr) ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  icache_byte_matches_ram ram (hart_icache h) ->
  scalar_exact_board_translated_range_pair_body sys (set_icache (set_tlb h tlb1) ic1)
    w imm rs tlb2 matches ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  exists bytes data devices,
  matches bytes data devices /\
  let value := scalar_fp_load_bytes_value fmt bytes in
  let txns := fetch_txns ++ data in
  let retired := retire_to (write_freg (set_icache (set_tlb h tlb2) ic1) rd
    value) (bv_add_Z (hart_pc h) ilen) in
  let sys_final := scalar_source_board_tick (scalar_source_board retired sys ram) in
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime (bus_route_step board (MasterHart 0))
    h sys (mkHartMacroObservation HRetired txns) retired sys /\
  board_mmio_trace board txns  = devices /\
  waiting = false /\ final_mem = mem /\
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired /\
  scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
  R_scalar_exact_board_boundary 0x80000000 sys_final retired final /\
  scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff w va Hfp Hboundary
    Hwait Hnone Hmatched Hactive_run Hpaging Hsatp Hstatus Hlegal Hpmm Hcoherent Hprovider Hrun.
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
  set (entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) ilen)).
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
  destruct (scalar_fetch_data_hart_frame_at ilen h s_irq fetched entry tlb1 ic1 Hirq_rel Hfetch_frame
    (fun r _ => eq_refl)) as (Hentry_hart & Hlanding & Hpostfetch & Hnext & Hentry_data_frame).
  destruct (scalar_counter_gates_after_fetch_data cs s_irq entry
    (R_hart_counter_inhibit _ _ Hirq_rel) Hcycle Hretire Hentry_data_frame)
    as (Hentry_cycle & Hentry_retire).
  assert (Hfetched_misa : ST.register_lookup SailPostlude.sail_misa_reg fetched =
    ST.register_lookup SailPostlude.sail_misa_reg s).
  { rewrite Hfetch_frame by discriminate.
    rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  pose proof (R_hart_frame_tlb _ _ _ (R_hart_sample_retirement h s_irq Hirq_rel) Hfetch_frame)
    as Hfetched_hart.
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_frame Hpmm) as Hentry_pmm.
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hirq_active.
  assert (HS_entry : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa entry))
    (MachineWord.N_to_word 1 1) = true).
  { rewrite Hentry_lookup by (reflexivity || discriminate). exact HS. }
  assert (Hentry_hartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0).
  { rewrite Hentry_lookup by (reflexivity || discriminate). exact Hmhartid. }
  assert (Hentry_clint : R_clint_hart_zero (sys_clint sys) entry).
  { destruct Hdev as [[Hmsip Hcmp Htime] _].
    constructor; rewrite Hentry_lookup by (reflexivity || discriminate); assumption. }
  destruct (Hprovider entry Hpostfetch Hentry_cache HS_entry Hentry_pmm
    Hentry_hartid Hentry_clint Hentry_controls)
    as (translated & bytes & data & devices & ti & ta & tm & Hmatches & Hbytes &
      Hinfo & Haddr & Hread & Hload & Hdata_route & Hdevice_projection &
      Htranslated & Htranslated_cache & Hframe).
  set (payload := Z_to_bv (Z.to_N (8 * width_bytes_Z w)) (little_endian_to_bv 8 bytes)).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  assert (Hvread : sail_run handle
    (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
      (ST.Load ST.Data) false false false)
    (entry, mem) (Values.Ok payload) (translated, mem) (ti ++ (ta ++ tm))).
  { unfold Sail.vmem_read.
    eapply sail_run_bind with (v := ai); [exact Hinfo|].
    eapply sail_vmem_read_explicit_success.
    - intros T e [regs physical]. reflexivity.
    - exact Haddr.
    - exact Hread. }
  destruct (scalar_exact_board_fp_load_body_from_bytes
    (set_icache (set_tlb h tlb2) ic1) entry translated mem fmt imm rs rd bytes _ Hbytes
    Htranslated Hvread) as (t_exec & Hexec & Hwrite_related).
  exists bytes, data, devices.
  split; [exact Hmatches|].
  intros value txns retired sys_final.
  set (body := fp_dirty_fd (fp_write_freg translated rd value)) in *.
  change (R_hart (write_freg (set_icache (set_tlb h tlb2) ic1) rd value) body)
    in Hwrite_related.
  pose proof (R_hart_active _ _ Hwrite_related Hwait) as Hbody_active.
  pose proof (R_hart_no_trigger_index _ _ Hwrite_related) as Htrigger.
  destruct (Hactive_run _ _ _ _ Hfetched_hart ltac:(now rewrite Hfetched_misa)
    Hlanding Hirq Hreenter Hsail_fetch Hexec) as (info & t_active & Hactive).
  destruct (sail_scalar_retired_macro_inversion board step_no false s mem s_irq
    body mem final final_mem waiting _ t_update t_active trace Hupdate
    (R_hart_active h s Hrel Hwait) Hirq_active Hactive Hbody_active Htrigger Hrun)
    as (Hwaiting' & Hfinal & Hmem & Hobserved).
  pose proof (scalar_sail_board_ram_trace_routes 0x80000000 fetch_txns sys ram Hsingle
    ltac:(eapply scalar_successful_ram_transactions_routable; eassumption) Hfetch_bus) as Hfetch_route.
  replace (scalar_source_board_ram sys ram) with sys in Hfetch_route by (unfold ram; destruct sys; reflexivity).
  assert (Hsource_step : hart_step_direct cfg irqs mtime h (HBus txns) retired).
  { unfold txns, retired, value, scalar_fp_load_bytes_value.
    eapply (@StepUsing_FP_Load _ translate_addr_direct HartEvent (fun _ event => event))
      with (fw := fmt); try eassumption.
    rewrite Hempty. exact Hload. }
  assert (Hbus : bus_txns_step (bus_route_step board (MasterHart 0)) txns sys sys).
  { unfold txns. eapply bus_txns_step_append; eassumption. }
  pose proof (scalar_source_fp_load_retirement_from_served_data_at
    (bus_route_step board (MasterHart 0)) cfg irqs mtime h sys sys sys
    fmt rs rd (sext64 imm) raw ilen tlb1 ic1 tlb2 bytes
    fetch_txns data
    Hwait Hnone Hempty Hfp Hsource_fetch Hload Hfetch_route Hdata_route) as Hsource.
  assert (Hproject : board_mmio_trace board txns  = devices).
  { assert (Hrange : Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) fetch_txns).
    { eapply Forall_impl; [|eapply scalar_successful_ram_transactions_routable; eassumption].
      intros t Hreq. exact (proj1 Hreq). }
    pose proof (sail_board_ram_traffic_projects_empty 0x80000000 fetch_txns Hrange) as Hfetch_project.
    change (board_mmio_trace board fetch_txns = []) in Hfetch_project.
    unfold txns. rewrite (board_mmio_trace_app board fetch_txns), Hfetch_project.
    exact Hdevice_projection. }
  assert (Hrelated : R_hart retired final).
  { rewrite Hfinal. unfold body. unfold retired.
    assert (Hnext_translated : sail_nextpc translated = bv_add_Z (hart_pc h) ilen).
    { unfold sail_nextpc in *. now rewrite Hframe by discriminate. }
    rewrite <- Hnext_translated.
    eapply scalar_fp_load_clocked_hart_relation.
    - exact Hwrite_related.
    - unfold clock_gate in *. rewrite !Hframe by discriminate. exact Hentry_cycle.
    - rewrite Hframe by discriminate. exact Hentry_retire. }
  assert (Hclock_cache : forall direct_tlb, R_scalar_direct_translation_cache direct_tlb body ->
    R_scalar_direct_translation_cache direct_tlb final).
  { intros direct_tlb Hcache. rewrite Hfinal.
    exact (scalar_ram_store_clock_preserves_direct_cache direct_tlb body Hcache). }
  assert (Hwb : forall r,
    ST.register_beq r fp_mstatus_reg = false ->
    ST.register_beq r (ST.R_bitvector_64 (sail_freg rd)) = false ->
    ST.register_lookup r body = ST.register_lookup r translated).
  { intros r Hms Hfpreg. unfold body. now apply scalar_fp_write_lookup_other. }
  assert (Hbody_cache : R_scalar_direct_translation_cache (hart_tlb retired) body).
  { change (hart_tlb retired) with tlb2.
    apply (scalar_direct_cache_lookup_frame tlb2 translated); [|exact Htranslated_cache].
    apply Hwb; reflexivity. }
  assert (Htranslated_lookup : forall r, r <> sail_tlb_reg ->
    ST.register_beq r sail_nextpc_reg = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r translated = ST.register_lookup r s).
  { intros r Htlb Hpc Hinc Hreg. rewrite Hframe by exact Htlb.
    now apply Hentry_lookup. }
  assert (Hfinal_controls : scalar_board_controls_preserved s final).
  { intros r Hin. rewrite Hfinal, (scalar_board_controls_through_clock _ r Hin).
    unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      rewrite Hwb by fp_load_fixed_register rd;
      apply Htranslated_lookup; reflexivity || discriminate. }
  assert (Hdevices : R_sail_board_devices sys_final final).
  { rewrite Hfinal. apply (scalar_successful_postlude_ticks_board_devices sys).
    destruct Hdev as [[Hmsip Hcmp Htime] Hsignals].
    constructor.
    - constructor; rewrite Hwb by fp_load_fixed_register rd;
        rewrite Htranslated_lookup by (reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. rewrite !Hwb by fp_load_fixed_register rd.
      now rewrite !Htranslated_lookup by (reflexivity || discriminate). }
  assert (Hfinal_mip : scalar_mip_software_frame (hart_csr retired) final).
  { eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq);
      [reflexivity|reflexivity| |exact (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask)].
    unfold sail_mip_raw, r_mip. rewrite Hfinal, tick_clock_lookup_other,
      successful_try_step_state_lookup_other by reflexivity.
    rewrite Hwb by fp_load_fixed_register rd.
    unfold entry, put_sail_nextpc in Hframe.
    rewrite Hframe, register_lookup_set_other, Hfetch_frame,
      sample_retirement_lookup_other by (reflexivity || discriminate).
    reflexivity. }
  assert (Hreservation_final : R_sail_reservation (hart_reservation retired) final).
  { unfold R_sail_reservation in *. change (hart_reservation retired) with (hart_reservation h).
    rewrite Hfinal, tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    rewrite Hwb by reflexivity.
    now rewrite Htranslated_lookup by (reflexivity || discriminate). }
  assert (Hmhartid_final : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final = Z_to_bv 64 0).
  { rewrite Hfinal, tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    rewrite Hwb by fp_load_fixed_register rd.
    now rewrite Htranslated_lookup by (reflexivity || discriminate). }
  rewrite Hwaiting', Hmem in Hrun.
  pose proof (scalar_exact_board_readonly_routed_retirement_finish sys h s step_no retired txns
    final trace Hboundary_initial Hwait Hsource_step Hbus Hrelated (Hclock_cache _ Hbody_cache)
    Hfinal_mip Hfinal_controls Hdevices Hreservation_final Hmhartid_final Hrun) as [Hclocked Hexact].
  exact (conj Hsource (conj Hproject (conj Hwaiting' (conj Hmem
    (conj Hobserved (conj Hclocked (conj Hexact Hfinal_controls))))))).
Qed.

Theorem scalar_exact_board_observed_translated_routed_fp_load_reflects `{FloatOps}
    sys h s step_no raw fmt
    tlb1 ic1 tlb2 matches fetch_txns fetched t_fetch waiting final final_mem trace :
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
  let eff := effective_priv cs priv AccLoad in
  let w := scalar_fp_access_width fmt in
  let rs := bv_extract 15 5 raw in
  let rd := bv_extract 7 5 raw in
  let imm := bv_extract 20 12 raw in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  bv_extract 0 7 raw = Z_to_bv 7 0x07 ->
  bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt ->
  fp_enabled cs = true ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk 4 raw (decode32 raw) tlb1 ic1) (ST.F_Base raw) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  icache_byte_matches_ram ram (hart_icache h) ->
  scalar_exact_board_translated_range_pair_body sys (set_icache (set_tlb h tlb1) ic1)
    w imm rs tlb2 matches ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  exists bytes data devices,
  matches bytes data devices /\
  let value := scalar_fp_load_bytes_value fmt bytes in
  let txns := fetch_txns ++ data in
  let retired := retire_to (write_freg (set_icache (set_tlb h tlb2) ic1) rd
    value) (bv_add_Z (hart_pc h) 4) in
  let sys_final := scalar_source_board_tick (scalar_source_board retired sys ram) in
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime (bus_route_step board (MasterHart 0))
    h sys (mkHartMacroObservation HRetired txns) retired sys /\
  board_mmio_trace board txns  = devices /\
  waiting = false /\ final_mem = mem /\
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired /\
  scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
  R_scalar_exact_board_boundary 0x80000000 sys_final retired final /\
  scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff w rs rd imm va
    Hopcode Hwidth Hfp Hboundary Hwait Hnone Hmatched.
  rewrite (scalar_decode_raw_fp_load raw fmt Hopcode Hwidth) in Hmatched.
  eapply (scalar_exact_board_observed_translated_routed_fp_load_reflects_at
    sys h s step_no raw 4 (ST.F_Base raw) fmt imm rs rd
    tlb1 ic1 tlb2 matches fetch_txns fetched t_fetch waiting final final_mem trace);
    try eassumption.
  intros sampled body t_irq t_exec Hfetched Hmisa Hlanding Hirq Hreenter Hfetch Hexec.
  destruct (scalar_sail_decode_fp_load_on_board board mem h fetched raw fmt Hfetched
    Hfp ltac:(rewrite Hmisa; reflexivity) ltac:(intros _; rewrite Hmisa; reflexivity)
    Hopcode Hwidth) as (t_decode & Hdecode).
  destruct (sail_run_hart_active_scalar_base handle
    ltac:(intros T e [regs physical]; reflexivity) ltac:(intros; reflexivity)
    ltac:(intros; reflexivity)
    sampled mem fetched mem fetched mem body mem step_no raw
    (scalar_sail_fp_load fmt imm rs rd) false t_irq [] t_fetch t_decode t_exec
    (outcome := Sail.RETIRE_SUCCESS) Hirq Hreenter Hfetch Hdecode Hlanding I Hexec)
    as (t_active & Hactive).
  do 2 eexists. exact Hactive.
Qed.

Theorem scalar_exact_board_observed_routed_fldsp_reflects `{FloatOps}
    sys h s step_no half
    tlb1 ic1 tlb2 matches fetch_txns fetched t_fetch waiting final final_mem trace :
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
  let eff := effective_priv cs priv AccLoad in
  let fmt := Fp64 in
  let w := W8 in
  let rs := rvc_x2 in
  let rd := bv_extract 7 5 half in
  let imm := bv_zero_extend 12 (@concat_vec 6 3 (rvc_fp_doubleword_stack_uimm half) ('b"000")) in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  bv_extract 0 2 half = Z_to_bv 2 2 ->
  bv_extract 13 3 half = Z_to_bv 3 1 ->
  fp_enabled cs = true ->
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
  icache_byte_matches_ram ram (hart_icache h) ->
  scalar_exact_board_translated_range_pair_body sys (set_icache (set_tlb h tlb1) ic1)
    w imm rs tlb2 matches ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  exists bytes data devices,
  matches bytes data devices /\
  let value := scalar_fp_load_bytes_value fmt bytes in
  let txns := fetch_txns ++ data in
  let retired := retire_to (write_freg (set_icache (set_tlb h tlb2) ic1) rd
    value) (bv_add_Z (hart_pc h) 2) in
  let sys_final := scalar_source_board_tick (scalar_source_board retired sys ram) in
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime (bus_route_step board (MasterHart 0))
    h sys (mkHartMacroObservation HRetired txns) retired sys /\
  board_mmio_trace board txns  = devices /\
  waiting = false /\ final_mem = mem /\
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired /\
  scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
  R_scalar_exact_board_boundary 0x80000000 sys_final retired final /\
  scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff fmt w rs rd imm va
    Hquadrant Hfunct3 Hfp Hboundary Hwait Hnone Hmatched.
  rewrite (source_rvc_fldsp_decode half Hquadrant Hfunct3) in Hmatched.
  eapply (scalar_exact_board_observed_translated_routed_fp_load_reflects_at
    sys h s step_no (zext32 half) 2 (ST.F_RVC half) fmt imm rs rd
    tlb1 ic1 tlb2 matches fetch_txns fetched t_fetch waiting final final_mem trace);
    try eassumption.
  intros sampled body t_irq t_exec Hfetched Hmisa Hlanding Hirq Hreenter Hfetch Hexec.
  assert (HC : sail_misa_c_enabled fetched).
  { change (Sail._get_Misa_C (ST.register_lookup SailPostlude.sail_misa_reg fetched)
      = Z_to_bv 1 1). rewrite Hmisa. apply bv_eq. reflexivity. }
  pose proof (scalar_sail_fp_load_width_guard_runs reject_effects h fetched Fp64
    Hfetched Hfp ltac:(rewrite Hmisa; reflexivity)
    ltac:(intros _; rewrite Hmisa; reflexivity)) as HD.
  destruct (sail_decode_rvc_fldsp_runs_with_guard reject_effects fetched half HC
    (sail_zcd_enabled_runs reject_effects fetched HC HD) Hquadrant Hfunct3) as [td Hdecode].
  assert (Hredirected : sail_run handle (Sail.execute (sail_rvc_fldsp_redirect half))
    (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2), mem)
    Sail.RETIRE_SUCCESS (body, mem) t_exec) by exact Hexec.
  destruct (sail_scalar_run_hart_active_rvc_redirect board mem sampled fetched step_no half
    (sail_rvc_fldsp_instruction half) (sail_rvc_fldsp_redirect half) _ body false
    t_irq [] t_fetch t_exec HC (ex_intro _ td Hdecode) (sail_rvc_fldsp_execute_as half)
    Hirq Hreenter Hfetch Hlanding Hredirected) as (t_active & Hactive).
  do 2 eexists. exact Hactive.
Qed.
