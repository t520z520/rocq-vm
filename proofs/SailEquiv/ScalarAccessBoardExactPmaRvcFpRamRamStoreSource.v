(** * Source case for a compressed FP store split across two RAM fragments *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaTranslation ICacheBoundary
  ScalarAccessBoardExactPmaTwoFragmentRamStore ScalarAccessExecuteStore MacroSchedule
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardExactPmaMixedRawDataTrapReplay.

Import ListNotations.
Open Scope Z_scope.

Local Definition rvc_store_ramram_board := sail_rva20s64_board_config 0x80000000.
Local Definition rvc_store_ramram_cfg := board_to_platform_cfg rvc_store_ramram_board 0.
Local Definition rvc_store_ramram_bus :=
  ram_bus_step (vb_ram_base rvc_store_ramram_board) (vb_ram_size rvc_store_ramram_board).

Definition scalar_exact_board_rvc_fp_ram_ram_store_source_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs rvc_store_ramram_board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists half fetch_txns tlb ic rs src (imm : bv 12)
    first pa_low pa_high walk_low walk_high tlb_mid tlb_data,
    let cs := hart_csr h in
    let eff := effective_priv cs (hart_priv h) AccStore in
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let bytes := word_to_le_bytes W8 (read_freg h src) in
    let mid_ram := mem_write_bytes (sys_ram sys) pa_low (firstn (Z.to_nat first) bytes) in
    fetch_instr_direct rvc_store_ramram_cfg h fetch_txns
      (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step rvc_store_ramram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) /\
    is_aligned va W8 = false /\
    0 < first < 8 /\
    @Sail.split_on_page_boundary 64 va 8 = ST.returnM (first, 8 - first) /\
    translation_active cs eff = true /\
    translate_addr_direct rvc_store_ramram_cfg cs tlb (hart_priv h) AccStore va
      walk_low (TransOk pa_low tlb_mid) /\
    bus_txns_step rvc_store_ramram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    scalar_first_denied
      (scalar_physical_checks cs eff AccStore pa_low (Z.to_nat first) pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base rvc_store_ramram_board)
      (vb_ram_size rvc_store_ramram_board) pa_low (Z.to_nat first) = true /\
    translate_addr_direct rvc_store_ramram_cfg cs tlb_mid (hart_priv h) AccStore
      (@add_vec_int 64 va first) walk_high (TransOk pa_high tlb_data) /\
    bus_txns_step rvc_store_ramram_bus walk_high mid_ram mid_ram /\
    scalar_first_denied
      (scalar_physical_checks cs eff AccStore pa_high (Z.to_nat (8 - first)) pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base rvc_store_ramram_board)
      (vb_ram_size rvc_store_ramram_board) pa_high (Z.to_nat (8 - first)) = true /\
    (icache_byte_matches_ram (sys_ram sys) ic ->
      icache_byte_matches_ram
        (mem_write_bytes mid_ram pa_high (skipn (Z.to_nat first) bytes)) ic).

Definition scalar_exact_board_rvc_fp_ram_ram_store_source_input
    `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h, mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    scalar_exact_board_rvc_fp_ram_ram_store_source_case sys h.

