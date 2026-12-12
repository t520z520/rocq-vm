(** * Connect a translated pair of translated CLINT words to FLD *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessReadRam ScalarAccessSourceBoardMacro SailBridge SailRun PmpEquiv FenceEquiv
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv ClintEquiv_Profile IrqEquivTimerProfile
  ScalarAccessPaging ScalarAccessSetupPmm ScalarAccessPointerMask ScalarMstatusModePreservation
  ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache Sv39EquivPmpScan
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessVirtualRead ScalarAccessVirtualReadPacking
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighRamFromWalk
  ScalarAccessBoardExactPmaClintTranslatedHighRamLoadFragment
  ScalarAccessBoardExactPmaTranslatedMmioProjection BoardMmioTrace.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintTranslatedSplitLoadSuccessSetup
  ScalarAccessBoardExactPmaTranslatedRangePairLoadBody
  ScalarAccessBoardExactPmaClintTranslatedSplitLoadProjection.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_clint_translated_split_load_success_body
    h sys (imm : mword 12) (rs : reg_id) pa_low pa_high second walk_low walk_high tlb_mid tlb' :
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  let fault_va := fst second in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) ->
  scalar_uniform_width pa_low 4%nat = W4 ->
  scalar_clint_window pa_low 4 ->
  ~ scalar_clint_native_register_rejected pa_low W4 ->
  pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true ->
  translate_addr_direct cfg cs tlb_mid priv AccLoad fault_va walk_high (TransOk pa_high tlb') ->
  scalar_clint_window pa_high 4 ->
  ~ scalar_clint_native_register_rejected pa_high W4 ->
  pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low ram ram ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high ram ram ->
  bus_txns_step (bus_route_step board (MasterHart 0)) walk_low sys sys ->
  bus_txns_step (bus_route_step board (MasterHart 0)) walk_high sys sys ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_translated_range_pair_body sys h W8 imm rs tlb'
    (fun _ _ devices => exists vlow vhigh, devices = [(BusLoad pa_low W4 RData, BusOk vlow);
      (BusLoad pa_high W4 RData, BusOk vhigh)]).
Proof.
  intros va cs priv tlb eff ram high_va Hmis Hactive Hplan Hsrc_low Hwidth
    Hwindow Haccept Hallow_low Hsrc_high Hwindow_high Haccept_high Hallow_high Hram_low Hram_high
    Hroute_low Hroute_high Hpaging Hsatp Hstatus Hlegal.
  intros body Hhart Hcache HS Hpmm Hhartid Hclint [Hregions Hhtif Huser Hsse Hpbmt].
  destruct (scalar_exact_board_clint_translated_split_load_success_setup
    h sys body imm rs pa_low pa_high second walk_low walk_high tlb_mid tlb'
    Hmis Hactive Hplan Hsrc_low Hwidth Hwindow Haccept Hallow_low Hsrc_high
    Hwindow_high Haccept_high Hallow_high Hram_low Hram_high Hroute_low Hroute_high
    Hhart Hcache Hpaging
    Hsatp Hstatus HS Hpmm Hhartid Hclint Hregions Hhtif (fun _ => Huser) Hsse Hpbmt Hlegal)
    as (translated & vlow & vhigh & ti & ta & tr & Hinfo & Haddress & Hread &
      Hload & Hbus & Hrelated & Hcache' & Hframe).
  set (low := (BusLoad pa_low W4 RData, BusOk vlow)).
  set (high := (BusLoad pa_high W4 RData, BusOk vhigh)).
  assert (Hprojection : board_mmio_trace board (walk_low ++ low :: walk_high ++ [high]) = [low; high]).
  { pose proof (scalar_exact_board_data_walk_projects_no_mmio cs priv tlb tlb_mid va
      pa_low AccLoad walk_low ram Hsrc_low Hram_low) as Hlow_mmio.
    pose proof (scalar_exact_board_data_walk_projects_no_mmio cs priv tlb_mid tlb' high_va
      pa_high AccLoad walk_high ram Hsrc_high Hram_high) as Hhigh_mmio.
    transitivity (low :: board_mmio_trace board [high]).
    - exact (scalar_exact_board_clint_split_read_projection [] walk_low walk_high [high]
        pa_low vlow eq_refl Hlow_mmio Hhigh_mmio Hwindow).
    - exact (f_equal (cons low)
        (scalar_exact_board_clint_singleton_load_projection pa_high W4 (BusOk vhigh) Hwindow_high)). }
  exists translated, (word_to_le_bytes W4 vlow ++ word_to_le_bytes W4 vhigh),
    (walk_low ++ low :: walk_high ++ [high]), [low; high], ti, ta, tr.
  split; [exists vlow, vhigh; reflexivity |].
  split; [rewrite length_app, !length_word_to_le_bytes; reflexivity |].
  exact (conj Hinfo (conj Haddress (conj Hread (conj Hload (conj Hbus
    (conj Hprojection (conj Hrelated (conj Hcache' Hframe)))))))).
Qed.
