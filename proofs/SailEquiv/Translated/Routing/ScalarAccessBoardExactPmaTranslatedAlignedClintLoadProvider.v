(** * Aligned CLINT reads after a served data translation *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus HartStateEquiv MachineRegisterEquiv FenceEquiv
  SailPostlude PmpEquiv ScalarAccessDirectTranslationCache ClintEquiv_Profile
  IrqEquivTimerProfile ScalarAccessVirtualEntry ScalarAccessFpLoadExecution
  ScalarAccessFpLoadRamBody ScalarAccessFpLoadValue FloatEquiv_Freg FloatEquiv_Dirty
  BoardMmioTrace ScalarAccessSourceBoardMacro ScalarAccessSetupPmm ScalarMstatusModePreservation ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  Sv39EquivPmpScan ScalarAccessPointerMask ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaDataWalkRouteTotal ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessBoardExactPmaTranslatedRangePairLoadBody
  ScalarAccessBoardExactPmaClintTranslatedAlignedLoadSuccessSetup
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaFpSplitLoadBody.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslatedRangePairLoadBody.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_translated_aligned_clint_load_provider
    h sys w (imm : mword 12) (rs : reg_id) pa walk tlb' :
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  scalar_clint_window pa (width_bytes_Z w) ->
  ~ scalar_clint_native_register_rejected pa w ->
  is_aligned va w = true ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = true ->
  scalar_source_single_hart sys ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_translated_range_pair_body sys h w imm rs tlb'
    (fun _ _ devices => exists v, devices = [(BusLoad pa w RData, BusOk v)]).
Proof.
  intros va cs priv tlb eff ram mem Hwindow Haccept Halign Hactive Hsource Hallow
    Hsingle Hram Hpaging Hsatp Hstatus Hlegal body Hhart Hcache HS Hpmm Hhartid Hclint
    [Hregions Hhtif Huser Hsse Hpbmt].
  pose proof (scalar_exact_board_data_walk_routes cs priv tlb tlb' va pa AccLoad walk sys
    Hsingle Hsource Hram) as Hroute.
  destruct (scalar_exact_board_clint_aligned_paged_load_setup
    h sys body w imm rs pa walk tlb' Hwindow Haccept Halign Hactive Hsource Hram Hroute
    Hhart Hclint Hcache Hpaging Hsatp Hstatus HS Hpmm Hhartid Hregions Hhtif
    (fun _ => Huser) Hsse Hpbmt Hlegal Hallow)
    as (translated & v & ti & ta & tm & Hinfo & Haddr & Hread & Hload & Hbus &
      Hprojection & Hresponse & Hrelated & Hcache' & Hframe).
  set (txn := (BusLoad pa w RData, BusOk v)).
  exists translated, (word_to_le_bytes w v), (walk ++ [txn]), [txn], ti, ta, tm.
  split; [exists v; reflexivity |].
  split; [apply length_word_to_le_bytes |].
  exact (conj Hinfo (conj Haddr (conj Hread (conj Hload (conj Hbus
    (conj Hprojection (conj Hrelated (conj Hcache' Hframe)))))))).
Qed.
