(** * Exact-PMA clocked board round for a Bare W8 MSIP[0] STORE *)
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
  ScalarAccessBoardExactPmaMsipStore ScalarAccessBoardMsipRoute
  ScalarAccessBoardExactPmaRoutedDeviceStoreRound
  ScalarAccessExecuteStore ScalarAccessActiveStore ScalarAccessVirtualEntry
  ScalarAccessRetiredMacro ScalarAccessRetiredState ScalarAccessMacroObservation
  ScalarAccessStoreRawDecode EcallEbreakEquiv MachineRegisterEquiv.

Import ListNotations.
Open Scope Z_scope.


Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition pa := scalar_board_msip0_write_pa.

Theorem scalar_exact_board_msip0_store_from_matched_fetch_with_controls `{FloatOps}
    sys h s step_no (imm : mword 12) (rs1 rs2 : reg_id) tlb ic fetch_bus fetched tf :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let raw := encode_store W8 imm rs1 rs2 in
  let h_read := set_icache (set_tlb h tlb) ic in
  let value := read_xreg h rs2 in
  let sys_written := scalar_source_write_msip0 sys value in
  let h_body := set_sbuf h_read [] in
  let h_final := retire_to h_body (bv_add_Z (hart_pc h) 4) in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys_written ram) in
  let txn := scalar_source_msip0_store_txn value in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) ram fetch_bus
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched tf ->
  icache_byte_matches_ram ram (hart_icache h) ->
  bv_add (read_xreg h rs1) (sext64 imm) = pa ->
  eff = PrivM ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_pmm_disabled s eff ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W8 AccStore = true ->
  exists final trace,
    board_mmio_trace board (fetch_bus ++ [txn]) = [txn] /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime
      (bus_route_step board (MasterHart 0)) h sys
      (mkHartMacroObservation HRetired (fetch_bus ++ [txn])) h_final sys_written /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache h_final) /\
    scalar_board_controls_preserved s final.
Proof.
  intros irqs mtime ram mem s_irq sampled cs eff raw h_read value sys_written h_body
    h_final sys_final txn Hboundary Hwait Hnone Hmatch Hcoherent Hva Hmachine Hstatus Hprofile
    Hsatp Hpmm0 Hlegal Hallow.
  apply (scalar_exact_board_clint_w8_store_from_matched_fetch sys h s step_no imm rs1 rs2
    tlb ic fetch_bus fetched tf pa
    (fun data state => ST.register_set r_msip (bool_to_bv 32 (bv_bit data 0)) state)
    (fun data st => mkClintState (<[0%nat := bv_bit data 0]> (clint_msip_map st)) (clint_mtimecmp_map st) (clint_mtime st))
    Hboundary Hwait Hnone Hmatch Hcoherent Hva Hmachine Hstatus Hprofile Hsatp Hpmm0 Hlegal Hallow
    eq_refl eq_refl eq_refl eq_refl).
  - intros state Hhartid.
    exact (scalar_sail_board_msip0_within_mmio_writable board state mem Hhartid).
  - exact (fun state Hhartid Hclint =>
      scalar_sail_board_msip0_w8_write_round 0x80000000 sys state value Hhartid Hclint).
  - intros state q Htime Hcmp Hip.
    now apply register_lookup_set_other, register_beq_false_of_neq.
Qed.
