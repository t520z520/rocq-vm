(** * Recover a split compressed STORE source page fault from the actual typed run *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart PMP Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv MachineRegisterEquiv PCBridge ClockBridge FenceEquiv
  MemComposition LrScEquiv SigEquiv ICacheBoundary SailBoardInputs IrqEquivTimerProfile
  IrqEquivSourceMipBridge IrqEquivUpdateFull PmpEquiv Sv39EquivWalkRun
  ScalarAccessUpdateMip SailIrqUpdate JumpAlignment RvcAddiComposition
  ScalarAccessDirectTranslationCache ScalarAccessBoardCachePostlude
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ScalarAccessPointerMask Sv39EquivPmpScan Sv39EquivWalkBody ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessSourceRamTrace RamChunks ScalarAccessAlignedVirtualLoad ScalarAccessTranslatedAlignment
  ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardSourceTranslationFault
  ScalarAccessBoardExactPmaTrapExcinstOffsetFinalize ScalarAccessBoardExactPmaLoadBoardFinishLength
  ScalarAccessCounterGates
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule
  ScalarAccessSourceBoardMacro ScalarAccessBoardSoftwareMip
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaObservedTrapFetchMatch
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaCompressedLoadReflect ScalarAccessActiveRvcInversion
  ScalarAccessExecuteStore ScalarAccessTrapHandler XRegBridge ScalarAccessPmaRangeComposition
  ScalarAccessSourceStoreTrapLength IrqEquivActive StoreBuffer.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTranslation
  ScalarAccessPaging ScalarAccessRvcOrdinaryStoreDecode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExecuteStoreInversion ScalarAccessStoreMacro
  ScalarAccessBoardExactPmaSplitStoreVirtualFaultReflect ScalarAccessTranslateWriteFaultSubruns
  ScalarAccessGeometry
  ScalarAccessBoardExactPmaStoreTranslationContext ScalarAccessSourceTranslationDeterminism.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaCompressedSplitStoreLowTranslationTrap
  ScalarAccessBoardExactPmaSplitStorePageFaultFromActual.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_observed_compressed_store_virtual_page_fault `{FloatOps}
    initial_ram disk sectors sys h s step_no half tlb1 ic1 fetch_txns fetched t_fetch
    waiting final final_mem trace trap_address :
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  let h_read := set_icache (set_tlb h tlb1) ic1 in
  let encoding := rvc_ordinary_store_encoding half in
  let instruction := rvc_store_instruction encoding in
  let w := rvc_store_width encoding in
  let rs1 := rvc_store_base encoding in
  let rs2 := rvc_store_data_register encoding in
  let imm := rvc_store_offset encoding in
  let redirected := ST.STORE (imm, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w) in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let info := active_rvc_redirect_info half sampled instruction redirected false in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  rvc_ordinary_store_bits half ->
  scalar_exact_board_fetch_match h sampled rom ram fetch_txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1)
    (ST.F_RVC half) tlb1 fetched t_fetch ->
  translation_active cs eff = true ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false (exception_code ExcStorePageFault) trap_address) ->
  exists fault_priv reported fault_pc executed t_write,
    R_hart h_read entry /\
    R_scalar_direct_translation_cache tlb1 entry /\
    hart_scalar_paging_profile h /\
    hart_satp_mode_legal h /\
    scalar_exact_board_sv39_controls 0x80000000 entry /\
    sv39_pmp_addresses_legal (csr_pmp cs) /\
    scalar_mstatus_mode_legal (csr_mstatus cs) /\
    scalar_pmm_disabled entry eff /\
    sail_run handle
      (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
        (scalar_store_payload w (read_xreg h rs2)) (ST.Store ST.Data) false false false)
      (entry, mem) (Values.Err (ST.Trap (fault_priv, reported, fault_pc))) executed t_write /\
    sail_exception_outcome reported = HTrap false (exception_code ExcStorePageFault) trap_address.
Proof.
  intros rom ram mem s_irq sampled entry h_read encoding instruction w rs1 rs2 imm redirected
    va cs priv eff info Hinvariant Hform Hmatch Hpaged Hmacro Hobserve.
  pose proof Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof Hmatch as (Hraw_fetch & Hfetch_bus & _ & Hsail_fetch & Hfetched & Hfetch_cache & Hfetch_frame).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (HC : sail_misa_c_enabled fetched).
  { change (Sail._get_Misa_C (ST.register_lookup SailPostlude.sail_misa_reg fetched) =
      Z_to_bv 1 1).
    change (ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa) in Hmisa.
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hfetched)).
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hhart)) in Hmisa.
    change (Sail._get_Misa_C (csr_misa (hart_csr h)) = Z_to_bv 1 1).
    rewrite Hmisa. apply bv_eq. reflexivity. }
  destruct (scalar_exact_board_reachable_observed_sync_trap_fetch_matches
    initial_ram disk sectors sys h s step_no waiting final final_mem trace (exception_code ExcStorePageFault) trap_address
    Hinvariant Hmacro Hobserve)
    as (Hwait & observed & executed & t_irq & t_dispatch & t_active & txns & source &
      result_fetch & source_tlb & actual_fetched & actual_t_fetch & _ & Hirq_active &
      Hdispatch & Hactive & _ & Houtcome & _ & _).
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & Hepc & Hsd & Hgva & Hvec & Hpmm).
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
  assert (Hpmm_eff : scalar_pmm_disabled s eff).
  { apply Hpmm. intro Hmachine. rewrite Hmachine in Hpaged. discriminate. }
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_controls_frame Hpmm_eff)
    as Hentry_pmm.
  destruct (rvc_ordinary_store_decode_execute_agrees reject_effects fetched half Hform HC)
    as (Hdecode_source & Hdecode_run & Hredirect).
  destruct (scalar_exact_board_compressed_data_entry h fetched tlb1 ic1 Hfetched Hfetch_cache)
    as (Hentry & Hentry_cache & _ & Hlanding).
  destruct (sail_run_hart_active_matched_rvc_redirect_execution_inversion board step_no
    sampled mem fetched half instruction redirected false t_dispatch [] t_fetch observed executed
    t_active HC Hdecode_run Hredirect Hdispatch Hreenter Hsail_fetch Hlanding Hactive)
    as (result & t_exec & Hexec & Hobs).
  assert (Hbody : sail_run handle
    (Sail.execute_STORE imm (ST.Regidx rs2) (ST.Regidx rs1) (width_bytes_Z w))
    (entry, mem) result executed t_exec) by exact Hexec.
  destruct (sail_execute_store_run_inversion handle imm (ST.Regidx rs1) (ST.Regidx rs2) w
    (entry, mem) result executed t_exec Hbody)
    as (value & write_state & [written|outer] & tread & twrite & Hread & Hwrite & Hresult & _).
  { rewrite Hobs, Hresult, (R_hart_active _ _ Hhart Hwait) in Houtcome. discriminate. }
  destruct (sail_rX_bits_runs reject_effects entry rs2) as [tread_expected HrX].
  rewrite <- (R_hart_xregs h_read entry Hentry rs2) in HrX.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ HrX) as Hread_expected.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hread Hread_expected)
    as (Hvalue & Hstate & _).
  subst value write_state result. rewrite Hobs in Hactive, Houtcome.
  rewrite (R_hart_active _ _ Hhart Hwait) in Houtcome.
  destruct outer as [u|insn|reason|u|u|trap|pending|u|ctrl|data|u];
    try destruct u; try destruct reason; cbn [sail_architectural_outcome] in Houtcome;
    try discriminate Houtcome.
  destruct trap as [[fault_priv reported] fault_pc].
  change (Some (sail_exception_outcome reported) =
    Some (HTrap false (exception_code ExcStorePageFault) trap_address)) in Houtcome.
  assert (Hlabel : sail_exception_outcome reported =
    HTrap false (exception_code ExcStorePageFault) trap_address) by congruence.
  exists fault_priv, reported, fault_pc, executed, twrite.
  split; [exact Hentry|]. split; [exact Hentry_cache|].
  split; [exact Hpaging|]. split; [exact Hsatp|]. split; [exact Hentry_controls|].
  split; [exact Hlegal|]. split; [exact Hstatus|]. split; [exact Hentry_pmm|].
  exact (conj Hwrite Hlabel).
Qed.

Theorem scalar_exact_board_observed_compressed_split_store_page_fault_source `{FloatOps}
    initial_ram disk sectors sys h s step_no half tlb1 ic1 fetch_txns fetched t_fetch
    waiting final final_mem trace trap_address first :
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  let h_read := set_icache (set_tlb h tlb1) ic1 in
  let encoding := rvc_ordinary_store_encoding half in
  let instruction := rvc_store_instruction encoding in
  let w := rvc_store_width encoding in
  let rs1 := rvc_store_base encoding in
  let rs2 := rvc_store_data_register encoding in
  let imm := rvc_store_offset encoding in
  let redirected := ST.STORE (imm, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w) in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let info := active_rvc_redirect_info half sampled instruction redirected false in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  rvc_ordinary_store_bits half ->
  scalar_exact_board_fetch_match h sampled rom ram fetch_txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1)
    (ST.F_RVC half) tlb1 fetched t_fetch ->
  scalar_compressed_store_split_start h va w = Some first ->

  (forall pa walk tlb',
    translate_addr_direct cfg cs tlb1 priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (Z.to_nat first) = true) ->
  (forall pa_low mid_tlb walk_low,
    let mid_ram := mem_write_bytes ram pa_low
      (firstn (Z.to_nat first) (word_to_le_bytes w (read_xreg h rs2))) in
    translate_addr_direct cfg cs tlb1 priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
    bus_txns_step bus walk_low ram ram ->
    forall pa walk tlb',
      translate_addr_direct cfg cs mid_tlb priv AccStore (@add_vec_int 64 va first) walk (TransOk pa tlb') ->
      bus_txns_step bus walk mid_ram mid_ram ->
      pma_check_range cfg pa (width_bytes_Z w - first) AccStore false false = None \/
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa
        (Z.to_nat (width_bytes_Z w - first)) = true) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false (exception_code ExcStorePageFault) trap_address) ->
  exists data_tlb data_txns final_ram,
    store_scalar_using translate_addr_direct cfg cs priv [] tlb1
      va w (word_to_le_bytes w (read_xreg h rs2)) data_txns
      (StoreFault ExcStorePageFault trap_address [] data_tlb) /\
    bus_txns_step bus data_txns ram final_ram.
Proof.
  intros rom ram mem s_irq sampled entry h_read encoding instruction w rs1 rs2 imm redirected
    va cs priv eff info Hinvariant Hform Hmatch Hgeometry Hroute_low Hroute_high
    Hmacro Hobserve.
  destruct (scalar_compressed_store_split_geometry h va w first Hgeometry)
    as (Hpaged & Hwidth & Hsplit).
  destruct (scalar_exact_board_observed_compressed_store_virtual_page_fault
    initial_ram disk sectors sys h s step_no half tlb1 ic1 fetch_txns fetched t_fetch
    waiting final final_mem trace trap_address Hinvariant Hform Hmatch Hpaged Hmacro Hobserve)
    as (fault_priv & reported & fault_pc & executed & twrite & Hentry & Hentry_cache &
      Hpaging & Hsatp & Hentry_controls & Hlegal & Hstatus & Hentry_pmm & Hwrite & Hlabel).
  exact (scalar_exact_board_split_store_page_fault_from_actual h_read entry rom ram rs1 rs2 imm w
    first fault_priv reported fault_pc trap_address executed twrite Hwidth Hsplit Hpaged Hentry
    Hentry_cache Hpaging Hsatp Hentry_controls Hlegal Hstatus Hentry_pmm Hroute_low Hroute_high
    Hwrite Hlabel).
Qed.
