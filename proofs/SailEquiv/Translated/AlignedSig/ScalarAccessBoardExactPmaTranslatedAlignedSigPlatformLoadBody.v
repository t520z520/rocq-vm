(** * Adapt the aligned translated SIG platform read to exact load retirement *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  BoardMmioTrace ScalarAccessSourceBoardMacro ScalarAccessSetupPmm ScalarMstatusModePreservation
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  Sv39EquivPmpScan ScalarAccessPointerMask ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaDataWalkRouteTotal ScalarAccessBoardExactPmaTranslatedRangePairLoadBody
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformLoadFromWalk
  ScalarAccessBoardExactPmaTranslatedSigPlatformLoadSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_translated_aligned_sig_platform_load_body
    h sys (imm : mword 12) (rs : reg_id) walk tlb' :
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  is_aligned va W4 = true ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk scalar_sig_platform_load_pa tlb') ->
  pmp_check (csr_pmp cs) eff scalar_sig_platform_load_pa W4 AccLoad = true ->
  scalar_source_single_hart sys ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_translated_range_pair_body sys h W4 imm rs tlb'
    (fun bytes trace devices =>
      bytes = word_to_le_bytes W4 scalar_sig_platform_load_value /\
      trace = walk ++ [scalar_sig_platform_load_txn] /\
      devices = [scalar_sig_platform_load_txn]).
Proof.
  intros va cs priv tlb eff ram Halign Hactive Hsource Hallow Hsingle Hram
    Hpaging Hsatp Hstatus Hlegal.
  intros body Hhart Hcache HS Hpmm Hhartid Hclint [Hregions Hhtif Huser Hsse Hpbmt].
  pose proof (scalar_exact_board_data_walk_route cs priv tlb va AccLoad sys walk
    (TransOk scalar_sig_platform_load_pa tlb') Hsingle Hsource Hram)
    as (_ & Hroute & Hempty).
  set (mem := mkSailPhysicalMemory (sys_rom sys) ram).
  pose proof (scalar_paging_registers_from_hart h body eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (sail_scalar_access_setup_from_pmm_profile board h body mem false W4 rs imm
    Hhart Hstatus Hprofile HS Hpmm) as (ti & ta & tp & Hinfo & Haddress & Hpage).
  destruct (scalar_exact_board_aligned_sig_platform_load_success_from_walk
    h sys body va walk tlb' Halign Hactive Hsource Hram Hroute Hhart Hcache Hpaging Hsatp
    Hhartid Hregions Hhtif (fun _ => Huser) Hsse Hpbmt Hlegal Hallow)
    as (translated & ttrans & tread & _ & _ & Hread & Hload & Hbus & Hdevice &
      Hrelated & Hcache' & Hframe).
  exists translated, (word_to_le_bytes W4 scalar_sig_platform_load_value),
    (walk ++ [scalar_sig_platform_load_txn]), [scalar_sig_platform_load_txn], ti, ta, tread.
  split; [repeat split; reflexivity|].
  split; [apply length_word_to_le_bytes|].
  split; [exact Hinfo|]. split; [exact Haddress|]. split; [exact Hread|].
  split; [exact Hload|]. split; [exact Hbus|]. split.
  - change (board_mmio_trace board walk = []) in Hempty.
    change (board_mmio_trace board (walk ++ [scalar_sig_platform_load_txn]) = [scalar_sig_platform_load_txn]).
    rewrite board_mmio_trace_app, Hempty. exact Hdevice.
  - exact (conj Hrelated (conj Hcache' Hframe)).
Qed.
