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

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintTranslatedAlignedStoreSuccessRound
  ScalarAccessRvcOrdinaryStoreDecode ScalarAccessActiveRvc.
From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import JumpAlignment.
Import ListNotations.
Open Scope Z_scope.


Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Theorem scalar_exact_board_compressed_clint_translated_aligned_store_success_from_fetch `{FloatOps}
    sys h s step_no (half : word16) tlb ic fetch_bus fetched tf
    pa native walk tlb_data :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let encoding := rvc_ordinary_store_encoding half in
  let w := rvc_store_width encoding in
  let rs1 := rvc_store_base encoding in
  let rs2 := rvc_store_data_register encoding in
  let imm := rvc_store_offset encoding in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_body := set_sbuf (set_icache (set_tlb h tlb_data) ic) [] in
  let h_final := retire_to h_body (bv_add_Z (hart_pc h) 2) in
  let value := read_xreg h rs2 in
  let raw := zext32 half in
  let txn := scalar_source_device_store_txn pa w value in
  let data_trace := walk ++ [txn] in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  rvc_ordinary_store_bits half ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) ram fetch_bus
    (FetchOk 2 raw (decode16 half) tlb ic) (ST.F_RVC half) tlb fetched tf ->
  icache_byte_matches_ram ram (hart_icache h) ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_pmm_disabled s eff ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb (hart_priv h) AccStore va walk (TransOk pa tlb_data) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  bv_unsigned pa < 0x020C0000 ->
  0x02000000 < bv_unsigned pa + width_bytes_Z w ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w = Some native ->
  exists sys_written final trace,
    let sys_final := scalar_source_board_tick (scalar_source_board h_final sys_written ram) in
    sys_rom sys_written = sys_rom sys /\
    sys_ram sys_written = ram /\
    scalar_exact_board_timer_effect sys txn sys_written /\
    board_mmio_trace board (fetch_bus ++ data_trace) = [txn] /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime (bus_route_step board (MasterHart 0))
      h sys (mkHartMacroObservation HRetired (fetch_bus ++ data_trace)) h_final sys_written /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache h_final) /\
    scalar_board_controls_preserved s final.
Proof.
  intros irqs mtime ram mem s_irq sampled cs eff encoding w rs1 rs2 imm va h_read h_body h_final
    value raw txn data_trace Hboundary Hwait Hnone Hform Hmatch Hcoherent Hstatus Hprofile Hsatp
    Hpmm0 Hlegal Halign Hsource_data Hwalk Hstart Hend Hallow Hdecode.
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
  eapply (scalar_exact_board_clint_translated_aligned_store_success_from_fetch_dispatch
    sys h s step_no imm rs1 rs2 2 raw (decode16 half) (ST.F_RVC half) tlb ic fetch_bus fetched tf
    va pa w native walk tlb_data Hboundary Hwait Hnone Hmatch Hsource_decode
    Hcoherent eq_refl Hstatus Hprofile Hsatp Hpmm0 Hlegal Halign Hsource_data Hwalk
    Hstart Hend Hallow Hdecode).
  intros body_out td tre texec Hdispatch Hreenter Hlanding Hexec.
  destruct (sail_scalar_run_hart_active_rvc_redirect board mem sampled fetched step_no half
    (rvc_store_instruction encoding) (ST.STORE (imm, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w))
    (ST.Retire_Success tt) body_out false td tre tf texec
    HC Hdecode_run Hredirect Hdispatch Hreenter Hfetch Hlanding Hexec)
    as (tbody & Hactive).
  eexists _, tbody. exact Hactive.
Qed.
