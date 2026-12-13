(** * Observe a translated FLD reading two CLINT words *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchTotal.
From RocqVMProofs.SailEquiv Require Import MemComposition SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SailRunDeterminism BoundaryOutcomeAgreement MacroSchedule SeqMacroOutcome
  ScalarAccessLoadRawDecode ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaDataOutcomeSchedule ScalarAccessBoardExactPmaTimerOutcome
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardControls ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder ScalarAccessBoardExactPmaClintAlignedLoadRegister
  ScalarAccessPointerMask ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardClintWordLoadRoute ScalarAccessBoardExactPmaCompressedClintWideLoadData.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace PCBridge ClockBridge IrqEquivUpdateFull ICacheBoundary.
From RocqVMProofs.SailEquiv Require SailPostlude.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaClintTranslatedSplitLoadSuccessRound.

From RocqVMProofs.SailEquiv Require Import ScalarAccessRawFpMemoryEncoding
  ScalarAccessBoardExactPmaObservedFpRoutedLoadSchedule
  ScalarAccessBoardExactPmaTranslatedClintClintFldBody
  ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessBoardExactPmaSourceLabelledMatcherReplay.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_clint_clint_fld_input
    `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info (raw : word32),
      let imm := bv_extract 20 12 raw in
      let rs := bv_extract 15 5 raw in
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccLoad in
      let va := bv_add (read_xreg h rs) (sext64 imm) in
      let initial := ST.HART_ACTIVE tt in
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info = raw /\
      bv_extract 0 7 raw = Z_to_bv 7 0x07 /\
      bv_extract 12 3 raw = scalar_fp_mem_funct3 Fp64 /\
      fp_enabled cs = true /\
      is_aligned va W8 = false /\
      translation_active cs eff = true /\
      (forall fetch_txns tlb ic fetched t_fetch,
        scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic)
          (ST.F_Base raw) tlb fetched t_fetch ->
        exists pa_low pa_high tlb_mid tlb' walk_low walk_high second,
          scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
          translate_addr_direct cfg cs tlb (hart_priv h) AccLoad va walk_low (TransOk pa_low tlb_mid) /\
          scalar_uniform_width pa_low 4%nat = W4 /\
          scalar_clint_window pa_low 4 /\
          ~ scalar_clint_native_register_rejected pa_low W4 /\
          pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true /\
          translate_addr_direct cfg cs tlb_mid (hart_priv h) AccLoad (fst second) walk_high
            (TransOk pa_high tlb') /\
          scalar_clint_window pa_high 4 /\
          ~ scalar_clint_native_register_rejected pa_high W4 /\
          pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true /\
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low
            (sys_ram sys) (sys_ram sys) /\
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high
            (sys_ram sys) (sys_ram sys)).

Definition scalar_exact_board_clint_word_pair_read (devices : list BusTxn) : Prop :=
  exists pa_low pa_high vlow vhigh,
    scalar_clint_window pa_low 4 /\ scalar_clint_window pa_high 4 /\
    devices = [(BusLoad pa_low W4 RData, BusOk vlow); (BusLoad pa_high W4 RData, BusOk vhigh)].

Lemma scalar_exact_board_observed_clint_clint_fld_provider
    `{FloatOps} initial_ram disk sectors i s mem :
  scalar_exact_board_observed_clint_clint_fld_input initial_ram disk sectors i s mem ->
  scalar_exact_board_observed_routed_fp_load_success_input
    initial_ram disk sectors scalar_exact_board_clint_word_pair_read i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  split; [exact Hexit | split; [exact Htick |]].
  intros sys h waiting final final_mem trace Hmem Hboundary Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hboundary Hrun)
    as (info & raw & Htyped & Hcompressed & Hraw & Hopcode & Hwidth & Hfp &
      Hmis & Hactive & Hplan).
  exists info, raw, Fp64.
  refine (conj Htyped (conj Hcompressed (conj Hraw (conj Hopcode (conj Hwidth (conj Hfp _)))))).
  intros fetch_txns tlb ic fetched t_fetch Hfetch Hsingle Hpaging Hsatp Hstatus Hlegal.
  destruct (Hplan _ _ _ _ _ Hfetch)
    as (low & high & tlb_mid & tlb' & walk_low & walk_high & second & Hranges &
      Hlow & Hwidth_low & Hwindow & Haccept & Hallow_low & Hhigh & Hwindow_high &
      Haccept_high & Hallow_high & Hram_low & Hram_high).
  pose proof (scalar_exact_board_data_walk_routes _ _ _ _ _ _ AccLoad _ sys
    Hsingle Hlow Hram_low) as Hroute_low.
  pose proof (scalar_exact_board_data_walk_routes _ _ _ _ _ _ AccLoad _ sys
    Hsingle Hhigh Hram_high) as Hroute_high.
  pose proof (scalar_exact_board_clint_translated_split_load_success_body
    (set_icache (set_tlb h tlb) ic) sys (bv_extract 20 12 raw) (bv_extract 15 5 raw)
    low high second walk_low walk_high tlb_mid tlb' Hmis Hactive Hranges
    Hlow Hwidth_low Hwindow Haccept Hallow_low Hhigh Hwindow_high Haccept_high Hallow_high
    Hram_low Hram_high Hroute_low Hroute_high Hpaging Hsatp Hstatus Hlegal) as Hbody.
  exists tlb'.
  intros body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols.
  destruct (Hbody body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols)
    as (translated & bytes & txns & devices & ti & ta & tr & (vlow & vhigh & Hdevices) & Hrest).
  exists translated, bytes, txns, devices, ti, ta, tr.
  split; [exists low, high, vlow, vhigh; exact (conj Hwindow (conj Hwindow_high Hdevices)) | exact Hrest].
Qed.

Theorem scalar_exact_board_observed_clint_clint_fld_source_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_clint_clint_fld_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hadmit Hrun.
  exact (scalar_exact_board_observed_routed_fp_load_source_matcher initial_ram disk sectors
    scalar_exact_board_clint_word_pair_read i sys h s waiting final final_mem trace Hboundary
    (scalar_exact_board_observed_clint_clint_fld_provider _ _ _ _ _ _ Hadmit) Hrun).
Qed.
