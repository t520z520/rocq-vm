(** * Exact-PMA clocked C.SW and C.SWSP timer writes *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro SailPostlude SailPhysicalBus SailScalarPhysicalBus
  SeqMacroOutcome BoardMmioTrace ClockBridge MachineRegisterEquiv SailRunDeterminism
  ScalarAccessSourceBoardMacro ScalarMstatusModePreservation ScalarPagingProfilePreservation
  SatpModePreservation ScalarAccessPointerMask Sv39EquivPmpScan ICacheBoundary
  SailIrqUpdate IrqEquivUpdateFull ScalarAccessExecuteStore
  ScalarAccessBoardControls ScalarAccessBoardExactPmaBoundary ScalarAccessBoardClockSchedule
  ScalarAccessRvcOrdinaryStoreDecode ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaBareDeviceStoreWidth ScalarAccessBoardExactPmaCompressedTimerStoreRound
  ScalarAccessBoardExactPmaClintWordStore ScalarAccessBoardClintWordStoreRoute
  ClintEquiv_Profile ClintEquiv_TimerW4Store BoundaryOutcomeAgreement EcallEbreakEquiv
  ScalarAccessBoardExactPmaRoutedDeviceStoreWidthRound.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_compressed_w4_timer_store_from_matched_fetch `{FloatOps}
    sys h s step_no half tlb ic fetch_bus fetched tf (compare high : bool) :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let encoding := rvc_ordinary_store_encoding half in
  let pa := sail_clint_timer_word_store_pa compare high in
  let rs1 := rvc_store_base encoding in
  let rs2 := rvc_store_data_register encoding in
  let imm := rvc_store_offset encoding in
  let value := read_xreg h rs2 in
  let data := scalar_store_payload W4 value in
  let sys_written := scalar_source_write_clint_timer_word compare high sys data in
  let h_final := retire_to (set_sbuf (set_icache (set_tlb h tlb) ic) [])
    (bv_add_Z (hart_pc h) 2) in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys_written ram) in
  let txn := scalar_source_clint_timer_word_store_txn compare high data in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  rvc_ordinary_store_bits half ->
  rvc_store_width encoding = W4 ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) ram fetch_bus
    (FetchOk 2 (zext32 half) (decode16 half) tlb ic) (ST.F_RVC half) tlb fetched tf ->
  icache_byte_matches_ram ram (hart_icache h) ->
  bv_add (read_xreg h rs1) (sext64 imm) = pa ->
  eff = PrivM ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_pmm_disabled s eff ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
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
  intros irqs mtime ram mem sampled cs eff encoding pa rs1 rs2 imm value data sys_written
    h_final sys_final txn Hboundary Hwait Hnone Hform Hwidth Hmatch Hcoherent
    Hva Hmachine Hstatus Hprofile Hsatp Hpmm Hlegal Hallow.
  assert (Halign : is_aligned pa W4 = true) by (unfold pa; destruct compare, high; reflexivity).
  assert (Hsplit : split_access_chunks pa W4 = [(pa, W4)]) by
    (unfold pa; destruct compare, high; reflexivity).
  assert (Hpma : pma_check_range cfg pa 4 AccStore false false = Some pma_mmio_attrs) by
    (unfold pa; destruct compare, high; reflexivity).
  assert (Halign_sail : Sail.is_aligned_paddr (ST.Physaddr pa) 4 = true) by
    (unfold pa; destruct compare, high; reflexivity).
  assert (Htxn : scalar_source_device_store_txn pa W4 value = txn) by
    apply scalar_source_clint_timer_word_store_txn_agrees.
  assert (Hregisters : forall val state q,
    q <> r_mtime -> q <> r_mtimecmp -> q <> r_msip ->
    ST.register_lookup q
      (sail_clint_timer_word_store_registers compare high (sys_clint sys) state
        (scalar_store_payload W4 val)) = ST.register_lookup q state).
  { intros val state q Htime Hcmp _.
    unfold sail_clint_timer_word_store_registers.
    destruct compare; apply register_lookup_set_other, register_beq_false_of_neq; assumption. }
  pose proof (scalar_exact_board_compressed_clint_store_from_matched_fetch sys h s step_no half
    tlb ic fetch_bus fetched tf pa
    (fun val state => sail_clint_timer_word_store_registers compare high (sys_clint sys) state
      (scalar_store_payload W4 val))
    (fun val st => sail_clint_timer_word_store_state compare high st (scalar_store_payload W4 val))
    Hboundary Hwait Hnone Hform Hmatch Hcoherent Hva Hmachine Hstatus Hprofile Hsatp Hpmm Hlegal)
    as Hround.
  cbv beta zeta in Hround.
  change (rvc_store_width (rvc_ordinary_store_encoding half) = W4) in Hwidth.
  rewrite Hwidth in Hround.
  assert (Hwithin : forall state,
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) state = Z_to_bv 64 0 ->
    exists tr, sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 4)
      (state, mem) true (state, mem) tr).
  { intros state Hhartid.
    exact (scalar_sail_board_clint_timer_word_within_mmio_writable board state mem compare high Hhartid). }
  assert (Hwrite : forall state,
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) state = Z_to_bv 64 0 ->
    R_clint_hart_zero (sys_clint sys) state ->
    exists tr,
      let after := sail_clint_timer_word_store_registers compare high (sys_clint sys) state data in
      let action := scalar_source_device_store_txn pa W4 value in
      sail_run handle (Sail.mmio_write (ST.Physaddr pa) 4 data)
        (state, mem) (Values.Ok true) (after, mem) tr /\
      bus_route_step board (MasterHart 0) (fst action) sys (snd action) sys_written /\
      R_clint_hart_zero (sys_clint sys_written) after /\
      board_mmio_trace board [action] = [action]).
  { intros state Hhartid Hclint. cbv zeta.
    rewrite Htxn.
    exact (scalar_sail_board_clint_timer_word_write_round 0x80000000 sys state compare high data
      Hhartid Hclint). }
  destruct (Hround Hallow Halign Hsplit Hpma Halign_sail Hwithin Hwrite (Hregisters value))
    as (final & trace & Hprojection & Hsource & Hrun & Hobserve & Hclock & Hboundary' & Hcache & Hcontrols).
  exists final, trace.
  split; [now rewrite <- Htxn|].
  split; [now rewrite <- Htxn|].
  exact (conj Hrun (conj Hobserve (conj Hclock (conj Hboundary' (conj Hcache Hcontrols))))).
Qed.
