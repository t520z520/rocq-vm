(** * Replay a committed RAM word followed by a translated SIG PMP fault *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps Decode PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge ICacheBoundary
  HartStateEquiv MachineRegisterEquiv RamChunks MemComposition IrqEquivTimerProfile
  IrqEquivUpdateFull SailIrqUpdate IrqEquivSourceMipBridge PmpEquiv Sv39EquivPmpScan Sv39EquivWalkBody
  ScalarAccessBoardBoundary ScalarAccessBoardFetchReplay ScalarAccessBoardSourceTranslationFault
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
  ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaCompressedTranslatedRamLowHighStoreFaultRound
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStorePmpFaultFromWalk
  ScalarAccessBoardExactPmaTrapExcinstOffsetFinalizeRam ScalarAccessActiveRvcMemory
  ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaTimerOutcome
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintStoreTrapFinalize SailIrqUpdate ClintEquiv_Profile
  SigEquiv BoardMmioTrace
  ScalarAccessBoardExactPmaClintSplitWindowSource.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_compressed_translated_ram_low_sig_high_store_pmp_fault_from_fetch `{FloatOps}
    sys h s step_no (half : word16)
    tlb ic pa tlb_data fetch_bus walk_low walk_high second tlb_mid fetched t_fetch :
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
  let fault := fst second in
  let exc := ExcStoreAccessFault in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_data := set_icache (set_tlb h tlb_data) ic in
  let source := read_xreg h rs2 in
  let low_bytes := firstn 4 (word_to_le_bytes W8 source) in
  let buffer := sbuf_enqueue_bytes_aux pa low_bytes in
  let ram_mid := mem_write_bytes ram pa low_bytes in
  let mem_mid := mkSailPhysicalMemory rom ram_mid in
  let written := scalar_source_board_ram sys ram_mid in
  let pa_high := scalar_board_sig_version_write_pa_focused in
  let allowed_high := pmp_check (csr_pmp cs) eff pa_high W4 AccStore in
  let data_trace := walk_low ++ scalar_drain_txns buffer ++ walk_high in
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
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa tlb_mid) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa 4 pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa 4 = true ->
  translate_addr_direct cfg cs tlb_mid priv AccStore fault walk_high (TransOk pa_high tlb_data) ->
  allowed_high = false ->
  bus_txns_step ram_bus walk_low ram ram ->
  bus_txns_step ram_bus walk_high ram_mid ram_mid ->
  icache_byte_matches_ram ram (hart_icache h) ->
  (forall addr byte, ic !! addr = Some byte ->
    bv_unsigned addr < bv_unsigned pa \/ bv_unsigned pa + 4 <= bv_unsigned addr) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists final trace,
    let htrap := apply_trap h_data false code fault in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram_mid) in
    board_mmio_trace board data_trace = [] /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
      (mkHartMacroObservation (HTrap false code fault) (fetch_bus ++ data_trace)) htrap written /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem_mid trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code fault) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    scalar_board_controls_preserved s final /\
    icache_byte_matches_ram ram_mid (hart_icache htrap).
Proof.
  intros board cfg irqs mtime rom ram handle mem ram_bus bus cs priv eff encoding instruction rs1 rs2 imm redirected va raw fault exc code delegated vec h_read h_data
    source low_bytes buffer ram_mid mem_mid written pa_high allowed_high data_trace
    Hboundary Hwait Hnone Hfetch_ok Hform Hencoding_width Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm
    Halign Hactive_paging Hplan Hsource_low Hallow_low Hrange_low Hsource_high Hdeny_high
    Hwalk_low Hwalk_high Hcoherent Hdisjoint Hepc Hsd Hmachine Hvec.
  pose proof (scalar_exact_board_compressed_translated_ram_low_high_store_fault_from_fetch
    sys h s step_no half tlb ic pa tlb_data fetch_bus walk_low walk_high second tlb_mid fetched t_fetch []
    Hboundary Hwait Hnone Hfetch_ok Hform Hencoding_width Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm

    Halign Hactive_paging Hplan Hsource_low Hallow_low Hrange_low) as Hround.
  specialize (Hround ltac:(
    intros body Hsingle Hhart Hclint Hcache Hcontrols Hid;
    destruct (scalar_exact_board_translated_ram_low_sig_high_store_pmp_fault_from_walks
      h_read sys body va pa second walk_low walk_high tlb_mid tlb_data source
      Halign Hactive_paging Hplan Hsource_low Hallow_low Hrange_low Hsource_high Hdeny_high
      Hwalk_low Hwalk_high Hsingle Hhart Hclint Hcache Hpaging Hsatp Hcontrols Hid Hlegal)
      as (mid & high & tlo & thi & tdata & Hlow_run & Hhigh_run & Hlow_trace & Hhigh_trace
        & Hvirtual & Hwrite & Hbus & Hprojection & Hrel & Hhigh_cache & Hhigh_clint & Hframe);
    exists high, tdata;
    cbv beta iota zeta; repeat rewrite app_nil_r;
    exact (conj Hvirtual (conj Hwrite (conj Hbus (conj Hprojection
      (conj Hrel (conj Hhigh_cache (conj Hhigh_clint Hframe))))))))).
  specialize (Hround Hcoherent Hdisjoint Hepc Hsd Hmachine Hvec).
  cbv beta iota zeta in Hround.
  repeat rewrite app_nil_r in Hround.
  exact Hround.
Qed.
