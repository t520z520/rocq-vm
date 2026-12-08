From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaCompressedClintTranslatedAcceptedFirstStoreHighAccessFaultRound.
(** * Replay a committed CLINT low word followed by a PMP denial in the translated high RAM word *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps Decode PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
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
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreHighRamPmpFaultFromWalk
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaTimerOutcome
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintStoreTrapFinalize SailIrqUpdate ClintEquiv_Profile
  SigEquiv BoardMmioTrace
  ScalarAccessBoardExactPmaClintSplitWindowSource.

From RocqVMProofs.SailEquiv Require Import ScalarAccessFaultAddress.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_compressed_clint_translated_accepted_first_store_high_ram_pmp_fault_from_fetch `{FloatOps}
    sys h s step_no (half : word16)
    tlb ic pa tlb_data fetch_bus walk_low walk_high second pa_high fault_pa tlb_mid fetched t_fetch :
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
  let fault := scalar_fault_address (fst second) pa_high fault_pa in
  let exc := ExcStoreAccessFault in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_data := set_icache (set_tlb h tlb_data) ic in
  let source := read_xreg h rs2 in
  let payload := le_bytes_to_word64 (firstn 4 (firstn 4 (word_to_le_bytes W8 source))) in
  let txn := (BusStore pa W4 payload, BusOk (Z_to_bv 64 0)) in
  let data_trace := walk_low ++ txn :: walk_high in
  let written := ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge.scalar_clint_accepted_low_written
    sys payload in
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
  scalar_uniform_width pa 4%nat = W4 ->
  scalar_clint_window pa 4 ->
  ~ scalar_clint_native_register_rejected pa W4 ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  translate_addr_direct cfg cs tlb_mid priv AccStore (fst second) walk_high (TransOk pa_high tlb_data) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa_high 4 pma_ram_attrs) = Some fault_pa ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high 4 = true ->
  bus_txns_step ram_bus walk_low ram ram ->
  bus_txns_step ram_bus walk_high ram ram ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists final trace,
    let htrap := apply_trap h_data false code fault in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap written ram) in
    scalar_exact_board_timer_effect sys txn written /\
    board_mmio_trace board data_trace = [txn] /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
      (mkHartMacroObservation (HTrap false code fault) (fetch_bus ++ data_trace)) htrap written /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code fault) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram handle mem ram_bus bus cs priv eff encoding instruction rs1 rs2 imm redirected va raw fault exc code delegated vec h_read h_data
    source payload txn data_trace written
    Hboundary Hwait Hnone Hfetch_ok Hform Hencoding_width Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm
    Halign Hactive_paging Hplan Hsource_low Hwidth Hrange Haccept Hallow Hsource_high Hdenied_high Hrange_high
    Hwalk_low Hwalk_high Hepc Hsd Hmachine Hvec.
  unfold data_trace.
  replace (walk_low ++ txn :: walk_high) with (walk_low ++ txn :: (walk_high ++ []))
    by now rewrite app_nil_r.
  eapply (scalar_exact_board_compressed_clint_translated_accepted_first_store_high_access_fault_from_data
    sys h s step_no half tlb ic pa tlb_data fetch_bus walk_low walk_high [] fault fetched t_fetch
    Hboundary Hwait Hnone Hfetch_ok Hform Hencoding_width Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm);
    [|exact Hepc|exact Hsd|exact Hmachine|exact Hvec].
  intros body Hsingle Hbody Hbody_clint Hbody_cache Hbody_controls Hbody_id.
  destruct (scalar_exact_board_clint_translated_first_store_ram_high_pmp_fault_from_walks
    h_read sys body va pa pa_high fault_pa second walk_low walk_high tlb_mid tlb_data source
    Halign Hactive_paging Hplan Hsource_low Hwidth Hrange Haccept Hallow Hsource_high
    Hdenied_high Hrange_high Hwalk_low Hwalk_high
    Hsingle
    Hbody Hbody_clint Hbody_cache Hpaging Hsatp Hbody_controls Hbody_id Hlegal)
    as (translated & mid & written_regs & t_low & t_high & twrite
      & Hlow_run & Hhigh_run & Hlow_trace & Hhigh_trace & Hvirtual
      & Hstore & Hdata_bus & Heffect & Hprojection
      & Hwritten_rel & Hwritten_cache & Hwritten_clint & Hwritten_frame).
  exists written_regs, twrite.
  cbv beta iota zeta.
  rewrite ?app_nil_r.
  exact (conj Hvirtual (conj Hstore (conj Hdata_bus (conj Heffect (conj Hprojection
    (conj Hwritten_rel (conj Hwritten_cache (conj Hwritten_clint Hwritten_frame)))))))).
Qed.
