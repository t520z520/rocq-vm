(** * Exact-PMA clocked round for a routed Bare W8 CLINT register store *)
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
  ScalarAccessBoardExactPmaBareDeviceStore ScalarAccessBoardExactPmaRoutedDeviceStoreWidthRound
  ScalarAccessBoardExactPmaBareDeviceStoreWidth
  ScalarAccessExecuteStore ScalarAccessActiveStore ScalarAccessVirtualEntry
  ScalarAccessRetiredMacro ScalarAccessRetiredState ScalarAccessMacroObservation
  ScalarAccessStoreRawDecode EcallEbreakEquiv MachineRegisterEquiv.

Import ListNotations.
Open Scope Z_scope.


Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Theorem scalar_exact_board_clint_w8_store_from_matched_fetch `{FloatOps}
    sys h s step_no (imm : mword 12) (rs1 rs2 : reg_id) tlb ic fetch_bus fetched tf (pa : paddr)
    (write_device_register : word64 -> ST.regstate -> ST.regstate)
    (write_clint : word64 -> ClintState -> ClintState) :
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
  let sys_written := scalar_source_clint_update sys (write_clint value (sys_clint sys)) in
  let h_body := set_sbuf h_read [] in
  let h_final := retire_to h_body (bv_add_Z (hart_pc h) 4) in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys_written ram) in
  let txn := scalar_source_device_w8_store_txn pa value in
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
  is_aligned pa W8 = true ->
  split_access_chunks pa W8 = [(pa, W8)] ->
  pma_check_range cfg pa 8 AccStore false false = Some pma_mmio_attrs ->
  Sail.is_aligned_paddr (ST.Physaddr pa) 8 = true ->
  (forall state, ST.register_lookup (ST.R_bitvector_64 ST.mhartid) state = Z_to_bv 64 0 ->
    exists tr, sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 8)
      (state, mem) true (state, mem) tr) ->
  (forall state, ST.register_lookup (ST.R_bitvector_64 ST.mhartid) state = Z_to_bv 64 0 ->
    R_clint_hart_zero (sys_clint sys) state ->
    exists tr,
      sail_run handle (Sail.mmio_write (ST.Physaddr pa) 8 value) (state, mem) (Values.Ok true)
        (write_device_register value state, mem) tr /\
      bus_route_step board (MasterHart 0) (BusStore pa W8 value) sys (BusOk (Z_to_bv 64 0)) sys_written /\
      R_clint_hart_zero (sys_clint sys_written) (write_device_register value state) /\
      board_mmio_trace board [txn] = [txn]) ->
  (forall state r, r <> r_mtime -> r <> r_mtimecmp -> r <> r_msip ->
      ST.register_lookup r (write_device_register value state) = ST.register_lookup r state) ->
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
    Hsatp Hpmm0 Hlegal Hallow Halign Hsplit Hpma Haligned Hwithin Hwrite_device Hregister_frame.
  unfold txn.
  rewrite <- scalar_source_device_w8_store_txn_agrees.
  apply (scalar_exact_board_clint_store_width_from_matched_fetch sys h s step_no imm rs1 rs2
    tlb ic fetch_bus fetched tf pa W8 write_device_register write_clint
    Hboundary Hwait Hnone Hmatch Hcoherent Hva Hmachine Hstatus Hprofile Hsatp Hpmm0 Hlegal
    Hallow Halign Hsplit Hpma Haligned Hwithin).
  - intros state Hhartid Hclint.
    rewrite scalar_device_store_payload_w8, scalar_source_device_w8_store_txn_agrees.
    exact (Hwrite_device state Hhartid Hclint).
  - exact Hregister_frame.
Qed.
