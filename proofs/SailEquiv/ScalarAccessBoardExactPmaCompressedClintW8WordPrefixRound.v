(** * Compressed timer rounds for split CLINT doublewords with a successful first word *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Hart FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
  HartStateEquiv RamChunks StoreBuffer XRegBridge IrqEquivTimerProfile PmpEquiv Sv39EquivPmpScan
  MemComposition ScalarAccessPointerMask ScalarAccessPaging ScalarMstatusModePreservation
  ScalarAccessBoardScalarSetup ScalarAccessAlignedRange
  ScalarAccessUpdateMip SailBoardInputs IrqEquivUpdateFull IrqEquivSourceMipBridge
  FenceEquiv IrqEquivActive ICacheBoundary ScalarAccessTranslatedAlignment ScalarAccessSourceTranslation
  ScalarAccessBoardSourceWalk ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessBoardCachePostlude ScalarAccessDirectTranslationCache
  ScalarAccessBoardControls ScalarAccessBoardSoftwareMip ScalarAccessBoardTranslationProfile
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardMisaProfile ScalarAccessBoardClockMisaProfile ScalarAccessBoardReservationProfile
  ScalarAccessBoardPostlude ScalarAccessLoadState TryStepSuccess PrivEquiv_MretSretMacro
  LrScEquiv WfiBoundary ScalarPagingProfilePreservation SatpModePreservation Sv39EquivWalkBody
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaTwoFragmentRamLoadMacro
  ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaFetchCoherence.

From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveLoad
  ScalarAccessOrdinaryTrapHandler ScalarAccessLoadTrapMacro ScalarAccessSetupPmm
  ScalarAccessAlignedLoadFrameMacro ScalarAccessSampledNoIrq
  ScalarAccessBoardExactPmaBareLoadDenial
  ScalarAccessBoardExactPmaTrapExcinstOffsetFinalize
  ScalarAccessBoardExactPmaMisalignedRamLoadRound ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessLoadRawDecode ScalarAccessDecodedDataOpcode
  ScalarAccessGeometry MacroSchedule SailRunDeterminism BoardMmioTrace
  ScalarAccessBoardClintMacroSchedule ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaClintMisalignedWordLoadFault
  ScalarAccessBoardExactPmaClintWordPlusTwoLoadFault ScalarAccessBoardExactPmaClintWordMisalignedLoadData
  ScalarAccessBoardExactPmaClintW8PlusFourLoadSource ScalarAccessBoardExactPmaClintW8PlusFourLoadFault
  ScalarAccessFetchDataFrame ClintEquiv_Profile
  ScalarAccessBoardExactPmaLoadBoardFinishLength
  ScalarAccessBoardExactPmaObservedTrapFetchMatch ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessSampledActiveInversion
  ScalarAccessBoardExactPmaRetiredNoInterrupt.
From RocqVMProofs.SailEquiv Require SailIrqUpdate SailPostlude.

From RocqVMProofs.SailEquiv Require Import ScalarAccessStoreRawDecode
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintW8WordPrefixRoute
  ScalarAccessBoardExactPmaClintW8PlusFourStoreSource ScalarAccessBoardExactPmaClintW8PlusFourStoreRound
  ScalarAccessRvcOrdinaryLoadDecode ScalarAccessRvcOrdinaryStoreDecode
  ScalarAccessBoardExactPmaCompressedClintW8PlusFourLoadRound
  ScalarAccessBoardExactPmaCompressedClintW8PlusFourStoreRound.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_compressed_clint_w8_word_prefix_load_fault_from_matched_fetch `{FloatOps}
    pa initial_ram disk sectors sys h s step_no (half : word16)
    tlb ic fetch_bus fetched t_fetch waiting final final_mem trace cause trap_address :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let encoding := rvc_ordinary_load_encoding half in
  let w := rvc_load_width encoding in
  let rs := rvc_load_base encoding in
  let imm := rvc_load_offset encoding in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let raw := zext32 half in
  let code := exception_code ExcLoadAccessFault in
  let h_read := set_icache (set_tlb h tlb) ic in
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  rvc_ordinary_load_bits half ->
  w = W8 ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_bus (FetchOk 2 raw (decode16 half) tlb ic) (ST.F_RVC half) tlb fetched t_fetch ->
  scalar_clint_window pa 8 ->
  Z.rem (bv_unsigned pa) 8 = 4 ->
  sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) W4 = Some W4 ->
  va = pa ->
  eff = PrivM ->
  pmp_check (csr_pmp cs) eff pa W4 AccLoad = true ->
  pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccLoad = true ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false cause trap_address) ->
  exists timer,
    pa = scalar_clint_w8_plus_four_load_addr (Some timer) /\
    let fault := bv_add_Z pa 4 in
    let txns := scalar_clint_w8_plus_four_load_txns (Some timer) (sys_clint sys) in
    let htrap := apply_trap h_read false code fault in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    board_mmio_trace board (fetch_bus ++ txns) = txns /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
      (mkHartMacroObservation (HTrap false code fault) (fetch_bus ++ txns)) htrap sys /\
    sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false code fault) /\
    final_mem = mkSailPhysicalMemory (sys_rom sys_final) (sys_ram sys_final) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys_final htrap final.
Proof.
  intros irqs mtime rom ram mem cs priv eff encoding w rs imm va raw code h_read
    Hboundary Hwait Hform Hw Hmatch Hrange Halign Hwidth Haddr Hmachine Hfirst Hafter Hactual Hobserve.
  destruct (proj1 (scalar_clint_w8_word_prefix_classified pa Hrange Halign) Hwidth) as (timer & ->).
  exists timer. split; [reflexivity|].
  exact (scalar_exact_board_compressed_clint_w8_plus_four_load_fault_from_matched_fetch
    initial_ram disk sectors (Some timer) sys h s step_no half
    tlb ic fetch_bus fetched t_fetch waiting final final_mem trace cause trap_address
    Hboundary Hwait Hform Hw Hmatch Haddr Hmachine Hfirst Hafter Hactual Hobserve).
Qed.

Theorem scalar_exact_board_compressed_clint_w8_word_prefix_store_fault_from_matched_fetch `{FloatOps}
    pa initial_ram disk sectors sys h s step_no (half : word16)
    tlb ic fetch_bus fetched t_fetch waiting final final_mem trace cause trap_address :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let encoding := rvc_ordinary_store_encoding half in
  let w := rvc_store_width encoding in
  let rs1 := rvc_store_base encoding in
  let rs2 := rvc_store_data_register encoding in
  let imm := rvc_store_offset encoding in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let raw := zext32 half in
  let code := exception_code ExcStoreAccessFault in
  let h_read := set_icache (set_tlb h tlb) ic in
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  rvc_ordinary_store_bits half ->
  w = W8 ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_bus (FetchOk 2 raw (decode16 half) tlb ic) (ST.F_RVC half) tlb fetched t_fetch ->
  scalar_clint_window pa 8 ->
  Z.rem (bv_unsigned pa) 8 = 4 ->
  sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) W4 = Some W4 ->
  va = pa ->
  eff = PrivM ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore = true ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false cause trap_address) ->
  exists timer,
    pa = scalar_clint_w8_plus_four_load_addr (Some timer) /\
    let fault := bv_add_Z pa 4 in
    let txns := scalar_clint_w8_plus_four_store_txns (Some timer) (read_xreg h rs2) in
    let written := scalar_clint_w8_plus_four_store_sys (Some timer) sys (read_xreg h rs2) in
    let htrap := apply_trap h_read false code fault in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap written ram) in
    board_mmio_trace board (fetch_bus ++ txns) = board_mmio_trace board txns /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
      (mkHartMacroObservation (HTrap false code fault) (fetch_bus ++ txns)) htrap written /\
    sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false code fault) /\
    final_mem = mkSailPhysicalMemory (sys_rom sys_final) (sys_ram sys_final) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys_final htrap final.
Proof.
  intros irqs mtime rom ram mem cs priv eff encoding w rs1 rs2 imm va raw code h_read
    Hboundary Hwait Hform Hw Hmatch Hrange Halign Hwidth Haddr Hmachine Hfirst Hafter Hactual Hobserve.
  destruct (proj1 (scalar_clint_w8_word_prefix_classified pa Hrange Halign) Hwidth) as (timer & ->).
  exists timer. split; [reflexivity|].
  exact (scalar_exact_board_compressed_clint_w8_plus_four_store_fault_from_matched_fetch
    initial_ram disk sectors (Some timer) sys h s step_no half
    tlb ic fetch_bus fetched t_fetch waiting final final_mem trace cause trap_address
    Hboundary Hwait Hform Hw Hmatch Haddr Hmachine Hfirst Hafter Hactual Hobserve).
Qed.
