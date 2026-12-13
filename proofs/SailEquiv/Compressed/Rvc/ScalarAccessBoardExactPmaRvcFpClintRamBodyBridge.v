(** * Bridge a fetched compressed FLD split route from CLINT into RAM *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps PMP Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchMatch
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaFetch
  ScalarAccessBoardExactPmaObservedCompressedTrapFetchFocused ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaObservedRvcFpClintHighTranslationTrapSchedule
  ScalarAccessRvcFpEnabledDecode ScalarAccessBoardExactPmaObservedClintRamFldSchedule
  ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessBoardExactPmaTranslatedRangePairLoadBody
  ClockBridge
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessSourceBoardMacro
  ScalarAccessBoardMisaProfile
  JumpAlignment ScalarAccessFpLoadExecution ScalarAccessBoardExactPmaTranslatedClintRamFldBody
  ScalarAccessSampledNoIrq ScalarAccessUpdateMip
  ScalarAccessBoardExactPmaTranslation ScalarAccessPaging ScalarPagingProfilePreservation
  SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan.
From RocqVMProofs.SailEquiv Require Import IrqEquivSourceMipBridge.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import IrqEquivTimerProfile.
From RocqVMProofs.SailEquiv Require SailPostlude.
Import ListNotations.
Open Scope Z_scope.

Local Definition rvc_clint_ram_board := sail_rva20s64_board_config 0x80000000.
Local Definition rvc_clint_ram_cfg := board_to_platform_cfg rvc_clint_ram_board 0.
Local Definition rvc_clint_ram_bus := bus_route_step rvc_clint_ram_board (MasterHart 0).
Local Definition rvc_clint_ram_ram_bus :=
  ram_bus_step (vb_ram_base rvc_clint_ram_board) (vb_ram_size rvc_clint_ram_board).

(** The fetched halfword is decoded by the checked C.FLD/C.FLDSP bridge.  The
    resulting split-read body has the same CLINT-low/RAM-high shape as the
    established uncompressed FLD route. *)
Theorem scalar_exact_board_fetched_rvc_fp_clint_ram_split_body
    sys h s half (rd : freg_id) (rs : reg_id) (imm : bv 12)
    fetch_txns result tlb fetched fetch_trace
    pa_low pa_high mid_tlb final_tlb second walk_low walk_high
    (vlow : word32) :
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  scalar_exact_board_fetch_match_witness h (sample_retirement_state (sail_mip_before_callback s))
    (sys_rom sys) (sys_ram sys) fetch_txns result
    (ST.F_RVC half) tlb fetched fetch_trace ->
  fp_enabled (hart_csr h) = true ->
  decode16 half = Some (I_FLoad Fp64 rd rs (sext64 imm)) ->
  is_aligned (bv_add (read_xreg h rs) (sext64 imm)) W8 = false ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccLoad) = true ->
  scalar_virtual_ranges true (bv_add (read_xreg h rs) (sext64 imm)) W8 =
    [(bv_add (read_xreg h rs) (sext64 imm), 4%nat); second] ->
  fst second = @add_vec_int 64 (bv_add (read_xreg h rs) (sext64 imm)) 4 ->
  translate_addr_direct rvc_clint_ram_cfg (hart_csr h) (hart_tlb h) (hart_priv h)
    AccLoad (bv_add (read_xreg h rs) (sext64 imm)) walk_low (TransOk pa_low mid_tlb) ->
  scalar_uniform_width pa_low 4%nat = W4 ->
  scalar_clint_window pa_low 4 ->
  ~ scalar_clint_native_register_rejected pa_low W4 ->
  pmp_check (csr_pmp (hart_csr h))
    (effective_priv (hart_csr h) (hart_priv h) AccLoad) pa_low W4 AccLoad = true ->
  translate_addr_direct rvc_clint_ram_cfg (hart_csr h) mid_tlb (hart_priv h)
    AccLoad (fst second) walk_high (TransOk pa_high final_tlb) ->
  scalar_first_denied
    (scalar_physical_checks (hart_csr h)
      (effective_priv (hart_csr h) (hart_priv h) AccLoad) AccLoad pa_high 4 pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base rvc_clint_ram_board)
    (vb_ram_size rvc_clint_ram_board) pa_high 4 = true ->
  scalar_source_single_hart sys ->
  bus_txns_step rvc_clint_ram_ram_bus walk_low (sys_ram sys) (sys_ram sys) ->
  bus_txns_step rvc_clint_ram_ram_bus walk_high (sys_ram sys) (sys_ram sys) ->
  bus_txns_step rvc_clint_ram_bus walk_low sys sys ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus (hart_csr h)) ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  sail_misa_c_enabled fetched /\
  exists compressed,
    (exists decode_trace, sail_run (with_registers reject_effects)
      (Sail.ext_decode_compressed half) fetched compressed fetched decode_trace) /\
    Sail.execute compressed = ST.returnM (ST.ExecuteAs
      (scalar_sail_fp_load Fp64 imm rs rd)) /\
    scalar_exact_board_translated_range_pair_body sys h W8 imm rs final_tlb
      (fun bytes data_trace devices =>
        exists v, devices = [(BusLoad pa_low W4 RData, BusOk v)]).
Proof.
  intros Hboundary Hfetch Hfs Hdecode Hmis Hactive Hplan Hfault_va Hlow
    Hwidth_low Hwindow Haccept Hhigh Hallow_high Hrange Hsingle
    Hram_low Hram_high Hroute_low Hpaging Hsatp Hstatus Hlegal Hsv39.
  destruct (scalar_exact_board_fetched_rvc_fp_load_decode sys h s fetch_txns result tlb
    fetched fetch_trace half rd rs imm Hboundary Hfetch Hfs Hdecode)
    as (HC & compressed & Hcompressed & Hexecute).
  pose proof (scalar_exact_board_clint_translated_split_load_ram_high_body
    h sys imm rs pa_low pa_high second walk_low walk_high mid_tlb final_tlb
    Hmis Hactive Hplan Hlow Hwidth_low Hwindow Haccept Hhigh Hallow_high Hrange
    Hsingle Hram_low Hram_high Hroute_low Hpaging Hsatp Hstatus Hlegal Hsv39) as Hbody.
  exact (conj HC (ex_intro _ compressed (conj Hcompressed (conj Hexecute Hbody)))).
Qed.
