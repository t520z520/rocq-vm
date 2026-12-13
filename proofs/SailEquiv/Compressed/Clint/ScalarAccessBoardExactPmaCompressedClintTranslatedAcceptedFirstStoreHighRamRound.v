(** * Exact-PMA clocked round for a routed aligned translated CLINT register store *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPostlude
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

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreHighRamRound
  ScalarAccessRvcOrdinaryStoreDecode ScalarAccessActiveRvc.
From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import JumpAlignment.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource.

From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveRvcMemory.

Import ListNotations.
Open Scope Z_scope.


Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Theorem scalar_exact_board_compressed_clint_translated_first_store_ram_high_from_fetch `{FloatOps}
    sys h s step_no (half : word16) tlb ic fetch_bus fetched tf
    (pa pa_high : paddr) second walk_low walk_high tlb_mid tlb_data :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let encoding := rvc_ordinary_store_encoding half in
  let w := W8 in
  let rs1 := rvc_store_base encoding in
  let rs2 := rvc_store_data_register encoding in
  let imm := rvc_store_offset encoding in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let h_read := set_icache (set_tlb h tlb) ic in
  let value := read_xreg h rs2 in
  let raw := zext32 half in
  let payload := le_bytes_to_word64 (firstn 4 (firstn 4 (word_to_le_bytes w value))) in
  let txn := (BusStore pa W4 payload, BusOk (Z_to_bv 64 0)) in
  let written := ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge.scalar_clint_accepted_low_written
    sys payload in
  let high_bytes := skipn 4 (word_to_le_bytes w value) in
  let buffer := sbuf_enqueue_bytes_aux pa_high high_bytes in
  let ram' := mem_write_bytes ram pa_high high_bytes in
  let mem' := mkSailPhysicalMemory (sys_rom sys) ram' in
  let h_body := set_sbuf (set_icache (set_tlb h tlb_data) ic) [] in
  let h_pending := retire_to (set_sbuf h_body buffer) (bv_add_Z (hart_pc h) 2) in
  let h_final := set_sbuf h_pending [] in
  let data_trace := walk_low ++ txn :: walk_high in
  let trace_bus := (fetch_bus ++ data_trace) ++ scalar_drain_txns buffer in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  rvc_ordinary_store_bits half ->
  rvc_store_width encoding = W8 ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) ram fetch_bus
    (FetchOk 2 raw (decode16 half) tlb ic) (ST.F_RVC half) tlb fetched tf ->
  icache_byte_matches_ram ram (hart_icache h) ->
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
  (forall addr byte, ic !! addr = Some byte ->
    bv_unsigned addr < bv_unsigned pa_high \/ bv_unsigned pa_high + 4 <= bv_unsigned addr) ->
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
  intros irqs mtime ram mem s_irq sampled cs eff encoding w rs1 rs2 imm va h_read
    value raw payload txn written high_bytes buffer ram' mem' h_body h_pending h_final data_trace trace_bus Hboundary Hwait Hnone Hform Henc_width Hmatch Hcoherent Hstatus Hprofile Hsatp
    Hpmm0 Hlegal Halign Hactive_paging Hplan Hsource_low Hwidth Hwindow Haccept Hallow
    Hsource_high Hallow_high Hrange_high Hdisjoint Hwalk_low Hwalk_high.
  pose proof Hmatch as (_ & _ & _ & Hfetch & Hfetched & _).
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa_reg.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (HC : sail_misa_c_enabled fetched).
  { change (Sail._get_Misa_C (ST.register_lookup SailPostlude.sail_misa_reg fetched) =
      Z_to_bv 1 1).
    change (ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa) in Hmisa_reg.
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hfetched)).
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hhart)) in Hmisa_reg.
    change (Sail._get_Misa_C (csr_misa (hart_csr h)) = Z_to_bv 1 1).
    rewrite Hmisa_reg. apply bv_eq. reflexivity. }
  destruct (rvc_ordinary_store_decode_execute_agrees reject_effects fetched half Hform HC)
    as (Hsource_decode & Hdecode_run & Hredirect).
  cbv beta iota zeta in Hsource_decode, Hredirect.
  change (rvc_store_width (rvc_ordinary_store_encoding half) = W8) in Henc_width.
  rewrite Henc_width in Hsource_decode, Hredirect.
  eapply (scalar_exact_board_clint_translated_first_store_ram_high_from_fetch_dispatch
    sys h s step_no imm rs1 rs2 2 raw (decode16 half) (ST.F_RVC half) tlb ic fetch_bus fetched tf
    va pa pa_high second walk_low walk_high tlb_mid tlb_data Hboundary Hwait Hnone Hmatch Hsource_decode
    Hcoherent eq_refl Hstatus Hprofile Hsatp Hpmm0 Hlegal Halign Hactive_paging Hplan Hsource_low Hwidth Hwindow Haccept Hallow
    Hsource_high Hallow_high Hrange_high (or_intror Hdisjoint) Hwalk_low Hwalk_high).
  intros body_out td tre texec Hdispatch Hreenter Hlanding Hexec.
  destruct (sail_scalar_run_hart_active_rvc_redirect_memory board mem mem' sampled fetched step_no half
    (rvc_store_instruction encoding) (ST.STORE (imm, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w))
    (ST.Retire_Success tt) body_out false td tre tf texec
    HC Hdecode_run Hredirect Hdispatch Hreenter Hfetch Hlanding Hexec)
    as (tbody & Hactive).
  eexists _, tbody. exact Hactive.
Qed.
