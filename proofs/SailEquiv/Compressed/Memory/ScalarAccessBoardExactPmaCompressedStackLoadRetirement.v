(** * Realize the exact board retirement of an observed aligned stack-relative compressed LOAD *)
From Stdlib Require Import List ZArith.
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
  ScalarAccessSourceRamTrace RamChunks ScalarAccessAlignedVirtualLoad ScalarAccessBoardExactPmaLoadErrorOrigin
  ScalarAccessCounterGates ScalarAccessRetiredState ScalarAccessRetiredMacroInversion
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule
  ScalarAccessSourceBoardMacro ScalarAccessBoardSoftwareMip
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaRetiredFetchWitness ScalarAccessBoardExactPmaAlignedLoadExecutionReflect
  ScalarAccessSourceLoadRetirementLength ScalarAccessBoardExactPmaLoadBoardFinishLength
  ScalarAccessRvcStackWordMemoryDecode ScalarAccessRvcStackDoublewordMemoryDecode
  ScalarAccessBoardExactPmaCompressedStackLoadReflect.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_aligned_compressed_stack_load_retirement_reflects `{FloatOps}
    initial_ram disk sectors sys h s step_no half tlb1 ic1 fetch_txns fetched t_fetch
    waiting final final_mem trace (wide : bool) :
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  let h_read := set_icache (set_tlb h tlb1) ic1 in
  let w := if wide then W8 else W4 in
  let rs := rvc_x2 in
  let rd := bv_extract 7 5 half in
  let imm := if wide then bv_zero_extend 12 (rvc_stack_doubleword_memory_offset false half)
    else bv_zero_extend 12 (rvc_stack_word_memory_offset false half) in
  let instruction := if wide then sail_rvc_stack_doubleword_memory_instruction false half
    else sail_rvc_stack_word_memory_instruction false half in
  let redirected := ST.LOAD (imm, ST.Regidx rs, ST.Regidx rd, false, width_bytes_Z w) in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let info := active_rvc_redirect_info half sampled instruction redirected false in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  bv_extract 0 2 half = Z_to_bv 2 2 ->
  bv_extract 13 3 half = Z_to_bv 3 (if wide then 3 else 2) ->
  bv_unsigned rd <> 0 ->
  scalar_exact_board_fetch_match h sampled rom ram fetch_txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1)
    (ST.F_RVC half) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h_read ->
  hart_satp_mode_legal h_read ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va w = true ->
  (forall walk pa tlb',
    translate_addr_direct cfg cs tlb1 priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  exists pa tlb2 walk translated t_active,
    let bytes := mem_read_bytes ram pa (width_bytes w) in
    let value := le_bytes_to_sext64 w bytes in
    let data_txns := walk ++ [ram_read_txn ram RData (pa, w)] in
    let retired := retire_to (write_xreg (set_icache (set_tlb h tlb2) ic1) rd value)
      (bv_add_Z (hart_pc h) 2) in
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys ram) in
    fetch_instr_direct cfg h fetch_txns
      (FetchOk 2 (zext32 half) (Some (I_Load w true rd rs (sext64 imm))) tlb1 ic1) /\
    sail_run handle (Sail.run_hart_active step_no)
      (sampled, mem) (ST.Step_Execute (ST.Retire_Success tt, info))
      (sail_xwrite translated rd value, mem) t_active /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired ram /\
    waiting = false /\ final_mem = mem /\
    final = tick_clock_state (successful_try_step_state (sail_xwrite translated rd value)) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final retired final /\
    scalar_board_controls_preserved s final /\
    (scalar_pmm_disabled s PrivM -> scalar_pmm_disabled final PrivM).
Proof.
  intros rom ram mem s_irq sampled entry h_read w rs rd imm instruction redirected
    va cs priv eff irqs mtime info Hinvariant Hq Hf Hrd Hmatch Hpaging Hsatp Hstatus Hpmm Hlegal Haligned Hram Hmacro Hretired.
  pose proof Hinvariant as (_ & _ & Hboundary).
  pose proof Hmatch as (_ & _ & _ & _ & Hfetched & _ & Hfetch_frame).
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
  destruct (scalar_exact_board_aligned_compressed_stack_load_active_reflects
    h sampled fetched rom ram step_no half tlb1 ic1 fetch_txns false t_dispatch [] t_fetch
    (ST.Step_Execute (ST.Retire_Success tt, actual_info)) executed t_active wide
    Hq Hf Hrd HC Hmatch Hdispatch Hreenter Hpaging Hsatp Hstatus Hentry_pmm Hentry_controls
    Hlegal Haligned Hram Hactive)
    as (Hsource_fetch & Hfetch_bus & Hfetch_safe & Hentry & _ & Hnext & result & t_exec &
      Hexec & Hobs & Hdata).
  assert (Hretire_result : result = ST.Retire_Success tt) by congruence.
  change (ST.Step_Execute (ST.Retire_Success tt, actual_info) =
    ST.Step_Execute (result, info)) in Hobs.
  assert (Htyped : actual_info = info) by congruence.
  subst actual_info.
  destruct Hdata as [(_ & Hdata) | (error & Herr & Herr_result)].
  2: {
    pose proof (scalar_virtual_ranges_aligned va w (translation_active cs eff) Haligned) as Hranges.
    destruct (scalar_exact_board_single_fragment_load_error_is_trap h_read entry rom ram rs imm w
      error executed t_exec Hentry Hpaging Hsatp Hstatus Hentry_pmm Hranges Herr)
      as (trap_priv & ctx & trap_pc & Htrap).
    congruence. }
  destruct Hdata as (pa & tlb2 & walk & translated & _ & Hload & Hdata_bus & Hdata_safe
    & Hexecuted & Hbody_state & Hbody_cache & Htranslate).
  set (bytes := mem_read_bytes ram pa (width_bytes w)).
  set (value := le_bytes_to_sext64 w bytes).
  set (written := sail_xwrite translated rd value).
  set (source_written := write_xreg (set_icache (set_tlb h tlb2) ic1) rd value).
  change (executed = (written, mem)) in Hexecuted.
  subst executed.
  assert (Hsource_body : R_hart source_written written) by exact Hbody_state.
  assert (Hsource_active : hart_wait source_written = false).
  { unfold source_written, write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); exact Hwait. }
  pose proof (R_hart_no_trigger_index _ _ Hsource_body) as Hno_trigger.
  pose proof (R_hart_active _ _ Hsource_body Hsource_active) as Hbody_active.
  destruct (sail_scalar_retired_macro_inversion board step_no false s mem s_irq written mem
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
  destruct (scalar_counter_gates_after_load_write cs s_irq translated rd value
    (R_hart_counter_inhibit _ _ Hirq_rel) Hcycle Hretire Htranslated_frame) as [Hcycle_body Hretire_body].
  assert (Hcsr : hart_csr source_written = cs).
  { unfold source_written, write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  assert (Hnext_written : sail_nextpc written = bv_add_Z (hart_pc h) 2).
  { unfold written. rewrite xwrite_preserves_sail_nextpc.
    unfold sail_nextpc. rewrite Htranslate by discriminate. exact Hnext. }
  pose proof (scalar_retire_to_hart_agrees source_written written Hsource_body) as Hrelated.
  rewrite Hcsr, Hnext_written, <- Hend in Hrelated.
  specialize (Hrelated Hcycle_body Hretire_body Hno_trigger).
  assert (Hfinal_cache : R_scalar_direct_translation_cache tlb2 final).
  { rewrite Hend. now apply scalar_ram_store_clock_preserves_direct_cache. }
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final final_mem trace
    Hboundary Hwait Hmacro Hretired) as Hnone.
  pose proof (scalar_source_load_retirement_from_served_data_at_length cfg irqs mtime
    (vb_ram_base board) (vb_ram_size board) h ram w true rd rs (sext64 imm)
    2 (zext32 half) tlb1 ic1 tlb2 bytes fetch_txns (walk ++ [ram_read_txn ram RData (pa, w)])
    Hwait Hnone (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary)
    Hsource_fetch Hload Hfetch_bus Hdata_bus) as Hsource.
  assert (Hsafe : Forall scalar_ram_load_store_success
    (fetch_txns ++ (walk ++ [ram_read_txn ram RData (pa, w)]))).
  { apply Forall_app. exact (conj Hfetch_safe Hdata_safe). }
  assert (Hmacro_final : sail_macro_step handle step_no false (fun _ => true)
    s mem false final mem trace).
  { subst waiting final_mem. exact Hmacro. }
  pose proof (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask) as Hsoftware_irq.
  destruct (scalar_exact_board_load_finish_from_reflected_frame_at_length
    sys h s step_no 2 translated rd value tlb2 ic1 fetch_txns
    (walk ++ [ram_read_txn ram RData (pa, w)]) final trace Hboundary Hwait
    Hsoftware_irq Htranslated_frame Hsafe Hsource Hrelated Hfinal_cache Hend Hmacro_final)
    as (Hclocked & Hnext_boundary & Hcontrol_frame).
  pose proof (scalar_board_controls_frame_pmm s final PrivM Hcontrol_frame) as Hfinal_pmm.
  exists pa, tlb2, walk, translated, t_active.
  exact (conj Hsource_fetch (conj Hactive (conj Hsource (conj Hwaiting
    (conj Hfinal_mem (conj Hend (conj Hclocked (conj Hnext_boundary (conj Hcontrol_frame Hfinal_pmm))))))))).
Qed.
