(** * Clock a successful misaligned compressed STORE with exact RAM drains *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv MachineRegisterEquiv PCBridge ClockBridge FenceEquiv
  XRegBridge TryStepSuccess IrqEquivTimerProfile IrqEquivSourceMipBridge IrqEquivUpdateFull
  ScalarAccessUpdateMip SailIrqUpdate JumpAlignment RvcAddiComposition
  ScalarAccessDirectTranslationCache ScalarAccessBoardCachePostlude
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ScalarAccessPointerMask Sv39EquivPmpScan ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessSourceRamTrace ICacheBoundary ScalarAccessRamStoreICacheValues
  ScalarAccessExecuteStore ScalarAccessBoardExactPmaStoreErrorOrigin
  ScalarAccessCounterGates ScalarAccessRetiredState ScalarAccessRetiredMacroInversion
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule
  ScalarAccessSourceBoardMacro ScalarAccessBoardSoftwareMip
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaRetiredFetchWitness
  ScalarAccessSourceStoreRetirementLength ScalarAccessBoardExactPmaLoadBoardFinishLength
  ScalarAccessBoardExactPmaStoreBoardFinishLength
  ScalarAccessRvcMemoryDecode ScalarAccessBoardExactPmaCompressedStoreReflect.
From RocqVMProofs.SailEquiv Require Import ScalarAccessRvcOrdinaryStoreDecode
  ScalarAccessActiveRvcInversion ScalarAccessBoardExactPmaCompressedLoadReflect
  ScalarAccessBoardExactPmaMisalignedStoreRetiredData.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_misaligned_compressed_store_retirement_reflects `{FloatOps}
    initial_ram disk sectors sys h s step_no half tlb1 ic1 fetch_txns fetched t_fetch
    waiting final final_mem trace split :
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  let h_read := set_icache (set_tlb h tlb1) ic1 in
  let encoding := rvc_ordinary_store_encoding half in
  let w := rvc_store_width encoding in
  let rs1 := rvc_store_base encoding in
  let rs2 := rvc_store_data_register encoding in
  let imm := rvc_store_offset encoding in
  let instruction := rvc_store_instruction encoding in
  let redirected := ST.STORE (imm, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w) in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let info := active_rvc_redirect_info half sampled instruction redirected false in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  rvc_ordinary_store_bits half ->
  scalar_exact_board_fetch_match h sampled rom ram fetch_txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1)
    (ST.F_RVC half) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h_read ->
  hart_satp_mode_legal h_read ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va w = false ->
  scalar_exact_board_misaligned_store_retired_route h_read ram va w bytes ic1 split ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  exists tlb2 buffer data_txns before_drains final_ram translated t_active,
    let drain := scalar_drain_txns buffer in
    let retired := set_sbuf (retire_to (set_sbuf (set_icache (set_tlb h tlb2) ic1) buffer)
      (bv_add_Z (hart_pc h) 2)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys final_ram) in
    fetch_instr_direct cfg h fetch_txns
      (FetchOk 2 (zext32 half) (Some (I_Store w rs1 rs2 (sext64 imm))) tlb1 ic1) /\
    sail_run handle (Sail.run_hart_active step_no)
      (sampled, mem) (ST.Step_Execute (ST.Retire_Success tt, info))
      (translated, mkSailPhysicalMemory rom final_ram) t_active /\
    bus_txns_step bus data_txns ram before_drains /\
    bus_txns_step bus drain before_drains final_ram /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired ((fetch_txns ++ data_txns) ++ drain)) retired final_ram /\
    waiting = false /\ final_mem = mkSailPhysicalMemory rom final_ram /\
    final = tick_clock_state (successful_try_step_state translated) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final retired final /\
    scalar_board_controls_preserved s final.
Proof.
  intros rom ram mem s_irq sampled entry h_read encoding w rs1 rs2 imm instruction redirected
    va bytes cs priv eff irqs mtime info
    Hinvariant Hform Hmatch Hpaging Hsatp Hstatus Hpmm Hlegal Hmisaligned Hroute Hmacro Hretired.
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
    as (t_update & Hupdate & Hirq_rel & Hmip & Hmask).
  destruct (scalar_exact_board_reachable_observed_retirement_fetch_witness
    initial_ram disk sectors sys h s step_no waiting final final_mem trace Hinvariant Hmacro Hretired)
    as (Hwait & actual_info & executed & t_irq & t_dispatch & t_active & txns & source &
      result_fetch & source_tlb & actual_fetched & actual_t_fetch & _ & Hirq_active &
      Hdispatch & Hactive & _ & _ & _).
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
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_controls_frame Hpmm) as Hentry_pmm.
  destruct (rvc_ordinary_store_decode_execute_agrees reject_effects fetched half Hform HC)
    as (Hdecode_source & Hdecode_run & Hredirect).
  pose proof Hraw_fetch as Hsource_fetch. rewrite Hdecode_source in Hsource_fetch.
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _ Hsource_fetch Hfetch_bus)
    as Hfetch_safe.
  destruct (scalar_exact_board_compressed_data_entry h fetched tlb1 ic1 Hfetched Hfetch_cache)
    as (Hentry & Hentry_cache & Hnext & Hlanding).
  destruct (sail_run_hart_active_matched_rvc_redirect_execution_inversion board step_no
    sampled mem fetched half instruction redirected false t_dispatch [] t_fetch
    (ST.Step_Execute (ST.Retire_Success tt, actual_info)) executed t_active
    HC Hdecode_run Hredirect Hdispatch Hreenter Hsail_fetch Hlanding Hactive)
    as (result & t_exec & Hexec & Hobs).
  assert (Hretire_result : result = ST.Retire_Success tt) by congruence.
  assert (Htyped : actual_info = info) by (unfold info; congruence).
  subst actual_info result.
  assert (Hbody : sail_run handle
    (Sail.execute_STORE imm (ST.Regidx rs2) (ST.Regidx rs1) (width_bytes_Z w))
    (entry, mem) Sail.RETIRE_SUCCESS executed t_exec) by exact Hexec.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram
    fetch_txns 2 (zext32 half) (decode16 half) tlb1 ic1 ram
    Hsize Hcoherent Hraw_fetch Hfetch_bus)) as Hcoherent_fetch.
  destruct (scalar_exact_board_misaligned_store_retired_data_from_actual h_read entry rom ram w
    rs1 rs2 imm ic1 split executed t_exec Hentry Hentry_cache Hpaging Hsatp Hstatus Hentry_pmm
    Hentry_controls Hlegal Hmisaligned Hcoherent_fetch Hroute Hbody)
    as (tlb2 & buffer & data_txns & before_drains & final_ram & translated & Hstore & Hdata_bus &
      Hdrain & Hsafe_data & Hexecuted & Hbody_state & Hbody_cache & Htranslate & Hcoherent_final).
  set (body_mem := mkSailPhysicalMemory rom final_ram).
  set (source_read := set_icache (set_tlb h tlb2) ic1).
  set (retired := set_sbuf (retire_to (set_sbuf source_read buffer)
    (bv_add_Z (hart_pc h) 2)) []).
  change (executed = (translated, body_mem)) in Hexecuted.
  subst executed.
  assert (Hsource_body : R_hart source_read translated) by exact Hbody_state.
  pose proof (R_hart_no_trigger_index _ _ Hsource_body) as Hno_trigger.
  pose proof (R_hart_active _ _ Hsource_body Hwait) as Hbody_active.
  destruct (sail_scalar_retired_macro_inversion board step_no false s mem s_irq translated body_mem
    final final_mem waiting info t_update t_active trace Hupdate
    (R_hart_active _ _ Hhart Hwait) Hirq_active Hactive Hbody_active Hno_trigger Hmacro)
    as (Hwaiting & Hend & Hfinal_mem & _).
  assert (Htranslated_frame : scalar_fetch_data_reg_frame sampled translated).
  { eapply scalar_fetch_data_reg_frame_trans with (s' := entry).
    - exact Hentry_frame.
    - intros r Htlb _. exact (Htranslate r Htlb). }
  assert (Hzero_irq : scalar_board_clock_filters_clear s_irq).
  { pose proof (scalar_exact_boundary_clock _ _ _ _ Hboundary) as [Hcy Hir].
    split; unfold s_irq; rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity;
      assumption. }
  destruct (scalar_board_clock_filter_bits_clear s_irq
    (ST.register_lookup sail_priv_reg s_irq) Hzero_irq) as [Hcycle Hretire].
  destruct (scalar_counter_gates_after_fetch_data cs s_irq translated
    (R_hart_counter_inhibit _ _ Hirq_rel) Hcycle Hretire Htranslated_frame) as [Hcycle_body Hretire_body].
  assert (Hnext_translated : sail_nextpc translated = bv_add_Z (hart_pc h) 2).
  { unfold sail_nextpc. rewrite Htranslate by discriminate. exact Hnext. }
  pose proof (scalar_retire_to_hart_agrees source_read translated Hsource_body
    Hcycle_body Hretire_body Hno_trigger) as Hrelated.
  rewrite Hnext_translated, <- Hend in Hrelated.
  assert (Hfinal_hart : R_hart retired final).
  { unfold retired.
    replace (set_sbuf (retire_to (set_sbuf source_read buffer) (bv_add_Z (hart_pc h) 2)) [])
      with (retire_to source_read (bv_add_Z (hart_pc h) 2)).
    - exact Hrelated.
    - pose proof (R_hart_sbuf_nil _ _ Hsource_body) as Hempty.
      destruct source_read; cbn in Hempty. now subst. }
  assert (Hfinal_cache : R_scalar_direct_translation_cache tlb2 final).
  { rewrite Hend. now apply scalar_ram_store_clock_preserves_direct_cache. }
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final final_mem trace
    Hboundary Hwait Hmacro Hretired) as Hnone.
  pose proof (scalar_source_store_retirement_from_served_data_at_length cfg irqs mtime
    (vb_ram_base board) (vb_ram_size board) h ram ram before_drains final_ram w rs1 rs2 (sext64 imm)
    2 (zext32 half) tlb1 ic1 tlb2 buffer fetch_txns data_txns
    Hwait Hnone (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary)
    Hsource_fetch Hstore Hfetch_bus Hdata_bus Hdrain) as Hsource.
  assert (Hsafe : Forall scalar_ram_load_store_success
    ((fetch_txns ++ data_txns) ++ scalar_drain_txns buffer)).
  { rewrite <- app_assoc. apply Forall_app. exact (conj Hfetch_safe Hsafe_data). }
  assert (Hmacro_final : sail_macro_step handle step_no false (fun _ => true)
    s mem false final body_mem trace).
  { subst waiting final_mem. exact Hmacro. }
  pose proof (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask) as Hsoftware_irq.
  destruct (scalar_exact_board_store_finish_from_reflected_frame_at_length
    sys h s step_no 2 translated tlb2 ic1 buffer final_ram fetch_txns data_txns final trace
    Hboundary Hwait Hsoftware_irq Htranslated_frame Hsafe Hsource Hfinal_hart Hfinal_cache Hend Hmacro_final)
    as (Hclocked & Hexact & Hcontrol_frame).
  exists tlb2, buffer, data_txns, before_drains, final_ram, translated, t_active.
  cbn beta zeta.
  refine (conj Hsource_fetch (conj Hactive (conj Hdata_bus (conj Hdrain
    (conj Hsource (conj Hwaiting (conj Hfinal_mem (conj Hend (conj Hclocked _))))))))).
  split; [|exact Hcontrol_frame].
  split.
  - eapply rt_trans; [exact Hreach|].
    destruct Hclocked as [[Hschedule _ _] _].
    exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
  - split; [|exact Hexact].
    change (icache_byte_matches_ram final_ram ic1). exact Hcoherent_final.
Qed.
