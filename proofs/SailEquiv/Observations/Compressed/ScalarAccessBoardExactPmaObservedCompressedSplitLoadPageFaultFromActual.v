(** * Reflect an observed compressed split LOAD page fault directly from Sail *)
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
  ScalarAccessBoardExactPmaObservedSingletonLoadTranslationTrap
  ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect
  ScalarAccessBoardExactPmaLoadTranslationErrorReflect
  ScalarAccessBoardExactPmaLoadTranslationContext ScalarAccessBoardExactPmaTrapExcinstOffsetFinalize
  ScalarAccessCounterGates
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule
  ScalarAccessSourceBoardMacro ScalarAccessBoardSoftwareMip
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaObservedTrapFetchMatch
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessSourceLoadTrapLength ScalarAccessBoardExactPmaLoadBoardFinishLength
  ScalarAccessBoardExactPmaCompressedLoadReflect ScalarAccessActiveRvcInversion
  ScalarAccessExecuteLoadInversion.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTranslation
  ScalarAccessSourceTranslation ScalarAccessPaging
  ScalarAccessBoardExactPmaLoadVirtualErrorAddressPhase
  ScalarAccessBoardExactPmaTwoFragmentRamLoadFault ScalarAccessBoardExactPmaCompressedLoadRamExecutionReflect
  ScalarAccessRvcOrdinaryLoadDecode
  ScalarAccessReadRunInversion ScalarAccessBoardExactPmaCompressedSplitLoadPageFaultFromActual.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_split_compressed_load_observed_page_fault_source `{FloatOps}
    initial_ram disk sectors sys h s step_no half tlb1 ic1 fetch_txns fetched t_fetch
    waiting final final_mem trace trap_address first :
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  let h_read := set_icache (set_tlb h tlb1) ic1 in
  let encoding := rvc_ordinary_load_encoding half in
  let instruction := rvc_load_instruction encoding in
  let w := rvc_load_width encoding in
  let rs := rvc_load_base encoding in
  let rd := rvc_load_destination encoding in
  let imm := rvc_load_offset encoding in
  let redirected := ST.LOAD (imm, ST.Regidx rs, ST.Regidx rd, false, width_bytes_Z w) in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let va_high := @add_vec_int 64 va first in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let info := active_rvc_redirect_info half sampled instruction redirected false in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  rvc_ordinary_load_bits half ->
  scalar_exact_board_fetch_match h sampled rom ram fetch_txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1)
    (ST.F_RVC half) tlb1 fetched t_fetch ->
  scalar_compressed_load_split_start h va w = Some first ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs tlb1 priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (Z.to_nat first) = true) ->
  (forall pa_low mid_tlb walk_low reads_low,
    translate_addr_direct cfg cs tlb1 priv AccLoad va walk_low (TransOk pa_low mid_tlb) ->
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb1 [(va, Z.to_nat first)]
      (walk_low ++ reads_low) (LoadOk (mem_read_bytes ram pa_low (Z.to_nat first)) mid_tlb) ->
    bus_txns_step bus (walk_low ++ reads_low) ram ram ->
    forall pa walk tlb',
      translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk (TransOk pa tlb') ->
      bus_txns_step bus walk ram ram ->
      pma_check_range cfg pa (width_bytes_Z w - first) AccLoad false false = None \/
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board)
        pa (Z.to_nat (width_bytes_Z w - first)) = true) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false (exception_code ExcLoadPageFault) trap_address) ->
  exists data_tlb data_txns,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb1 va w data_txns
      (LoadFault ExcLoadPageFault trap_address data_tlb) /\
    bus_txns_step bus data_txns ram ram.
Proof.
  intros rom ram mem s_irq sampled entry h_read encoding instruction w rs rd imm redirected
    va va_high cs priv eff irqs mtime info ai Hinvariant Hform Hmatch Hgeometry
    Hram_low Hroute_high Hmacro Hobserve.
  destruct (scalar_compressed_load_split_geometry h va w first Hgeometry)
    as (Hpaged & Hbounds & Hsplit).
  change (translation_active cs eff = true) in Hpaged.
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
    initial_ram disk sectors sys h s step_no waiting final final_mem trace (exception_code ExcLoadPageFault) trap_address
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
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_controls_frame
    Hpmm_eff) as Hentry_pmm.
  destruct (rvc_ordinary_load_decode_execute_agrees reject_effects fetched half Hform HC)
    as (Hdecode_source & Hdecode_run & Hredirect).
  destruct (scalar_exact_board_compressed_data_entry h fetched tlb1 ic1 Hfetched Hfetch_cache)
    as (Hentry & Hentry_cache & _ & Hlanding).
  destruct (sail_run_hart_active_matched_rvc_redirect_execution_inversion board step_no
    sampled mem fetched half instruction redirected false t_dispatch [] t_fetch observed executed
    t_active HC Hdecode_run Hredirect Hdispatch Hreenter Hsail_fetch Hlanding Hactive)
    as (result & t_exec & Hexec & Hobs).
  assert (Hbody : sail_run handle
    (Sail.execute_LOAD imm (ST.Regidx rs) (ST.Regidx rd) false (width_bytes_Z w))
    (entry, mem) result executed t_exec) by exact Hexec.
  rewrite Hobs in Hactive, Houtcome.
  destruct (sail_execute_load_run_inversion handle imm (ST.Regidx rs) (ST.Regidx rd)
    false w (entry, mem) result executed t_exec Hbody)
    as (read_state & [payload|outer] & t_read & Hread & Hend).
  { destruct Hend as (_ & _ & Hsuccess & _).
    rewrite Hsuccess, (R_hart_active _ _ Hhart Hwait) in Houtcome. discriminate. }
  destruct Hend as (Hresult & Hresult_state & Hresult_trace).
  subst result.
  rewrite <- Hresult_state, <- Hresult_trace in Hread.
  clear Hresult_state Hresult_trace.
  destruct (scalar_exact_board_load_error_address_phase
    0x80000000 h_read entry mem w rs imm outer executed t_exec Hentry Hpaging Hsatp Hstatus
    Hentry_pmm Hread) as (inner & t_vmem & t_info & t_addr & Hfragment & Hoffset & _).
  destruct (scalar_exact_board_compressed_load_virtual_error_is_trap h_read entry rom ram rs imm
    w outer executed t_exec Hentry Hpaging Hsatp Hstatus Hentry_pmm Hread)
    as (fault_priv & reported & fault_pc & Htrap).
  rewrite Htrap in Houtcome, Hoffset. cbn [sail_architectural_outcome] in Houtcome.
  assert (Hlabel : sail_exception_outcome reported =
    HTrap false (exception_code ExcLoadPageFault) trap_address) by congruence.
  assert (Hallow_low : forall pa low low_end low_trace,
    sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) first
      (ST.Load ST.Data) ai false false false)
      (entry, mem) (Values.Ok (ST.Physaddr pa, low)) low_end low_trace ->
    0x80000000 <= bv_unsigned pa).
  { intros pa low low_end low_trace Hlow.
    destruct (scalar_translate_and_read_success_translation handle (ST.Virtaddr va) first ai
      (entry, mem) low_end low_trace (ST.Physaddr pa) low Hlow)
      as (translated & pbmt & meta & walk_trace & read_trace & Htranslate & _ & _).
    change (sail_run handle
      (Sail.translateAddr (ST.Virtaddr va) (pmp_sail_access AccLoad) (pmp_sail_priv eff))
      (entry, mem) (Values.Ok (ST.Physaddr pa, pbmt, meta)) translated walk_trace) in Htranslate.
    destruct (scalar_exact_board_translation_reflects 0x80000000 0 h_read entry rom ram AccLoad va
      (Values.Ok (ST.Physaddr pa, pbmt, meta)) translated walk_trace ltac:(lia)
      Hentry Hentry_cache Hpaging Hsatp Hentry_controls Hlegal Sv39PermLoad Htranslate)
      as (walk & outcome & Hsource & Hbus & _ & Hresult).
    destruct outcome as [reflected tlb'|exc]; cbn beta iota zeta in Hresult.
    - destruct Hresult as (Haddress & _).
      inversion Haddress; subst reflected pbmt meta.
      pose proof (Hram_low pa walk tlb' Hsource Hbus) as Hrange.
      change (sail_physical_byte_range 0x80000000 0x80000000 pa (Z.to_nat first) = true) in Hrange.
      unfold sail_physical_byte_range in Hrange.
      apply bool_decide_eq_true_1 in Hrange as [Hbase _]. exact Hbase.
    - destruct Hresult as (context & fault & Herror & _). discriminate Herror. }
  assert (Hai_gva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  destruct (scalar_exact_board_compressed_split_load_page_fault_from_actual h_read entry rom ram
    va w ai first inner executed t_vmem fault_priv reported fault_pc trap_address Hgeometry
    Hentry Hentry_cache Hpaging Hsatp Hentry_controls Hlegal eq_refl Hai_gva Hallow_low
    ltac:(intros; right; eapply Hram_low; eassumption) Hroute_high Hfragment Hoffset Hlabel)
    as (data_tlb & data_txns & translated & Hsource & Hdata & _).
  exists data_tlb, data_txns. exact (conj Hsource Hdata).
Qed.
