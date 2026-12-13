(** * Match a translated translated FLD with a CLINT low word and a SIG version high word *)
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
  ScalarAccessBoardExactPmaTranslatedRangePairLoadRound
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadBody
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedMmioProjection.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedFpTranslatedRoutedLoad ScalarAccessBoardExactPmaFpSplitLoadBody
  ScalarAccessBoardExactPmaClintTranslatedSplitLoadHighSigSetup
  ScalarAccessBoardExactPmaDataWalkRouteTotal
  ScalarAccessFpLoadExecution ScalarAccessRawFpMemoryEncoding
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintTranslatedSplitLoadHighSigSetup
  ScalarAccessBoardExactPmaTranslatedWordPairLoadBody ScalarAccessBoardExactPmaTranslatedRangePairLoadBody
  ScalarAccessBoardExactPmaDataWalkRouteTotal.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_translated_clint_sig_fld_success_input
    `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info raw second,
      let rs := bv_extract 15 5 raw in
      let imm := bv_extract 20 12 raw in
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
      scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
      translation_active cs eff = true /\
      (forall fetch_txns tlb ic fetched t_fetch,
        scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic)
          (ST.F_Base raw) tlb fetched t_fetch ->
        exists pa_low tlb_mid tlb' walk_low walk_high,
          translate_addr_direct cfg cs tlb (hart_priv h) AccLoad va walk_low
            (TransOk pa_low tlb_mid) /\
          scalar_uniform_width pa_low 4%nat = W4 /\
          scalar_clint_window pa_low 4 /\
          ~ scalar_clint_native_register_rejected pa_low W4 /\
          pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true /\
          translate_addr_direct cfg cs tlb_mid (hart_priv h) AccLoad (fst second) walk_high
            (TransOk scalar_sig_version_load_pa tlb') /\
          pmp_check (csr_pmp cs) eff scalar_sig_version_load_pa W4 AccLoad = true /\
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low
            (sys_ram sys) (sys_ram sys) /\
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high
            (sys_ram sys) (sys_ram sys)).

Theorem scalar_exact_board_observed_translated_clint_sig_fld_success
    `{FloatOps} initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_translated_clint_sig_fld_success_input
    initial_ram disk sectors i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (bus_route_step board (MasterHart 0)) h sys obs h' sys /\
    (exists pa v, board_mmio_trace board (macro_bus_trace obs) = [(BusLoad pa W4 RData, BusOk v); scalar_sig_version_load_txn]) /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs) /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' h' final.
Proof.
  intros Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & raw & second & Htyped & Hcompressed & Hraw & Hopcode & Hwidth & Hfp &
      Hmis & Hplan & Hactive_page & Htranslated).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  assert (Hobserve : sail_macro_observes_hart_outcome handle (input_step_no i) false
    s (board_memory sys) waiting trace HRetired).
  { unfold sail_macro_observes_hart_outcome. rewrite Hactive.
    eexists. split; [exact Htyped|reflexivity]. }
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info raw
    (proj1 Hboundary) Hrun Hobserve ltac:(now rewrite Hactive) Hcompressed Hraw)
    as (Hwait & fetch_txns & tlb & ic & fetched & t_fetch & Hmatching & _).
  destruct (Htranslated fetch_txns tlb ic fetched t_fetch Hmatching)
    as (pa_low & tlb_mid & tlb' & walk_low & walk_high &
      Hsrc_low & Hwidth_low & Hwindow_low & Haccept_low & Hallow_low & Hsrc_high &
      Hallow_high & Hwalk_low & Hwalk_high).
  destruct Hboundary as ((Hreach & Hcoherent & Hexact) & Hpmm_machine).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hexact)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & _ & _ & _ & _ & Hpmm).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i) waiting
    final final_mem trace Hexact Hwait Hrun Hobserve) as Hnone.
  assert (Heffective_pmm : scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccLoad)).
  { apply Hpmm. intros _. exact Hpmm_machine. }
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hexact) as Hsingle.
  pose proof (scalar_exact_board_data_walk_routes (hart_csr h) (hart_priv h)
    tlb_mid tlb' (fst second) scalar_sig_version_load_pa AccLoad walk_high sys Hsingle Hsrc_high Hwalk_high)
    as Hroute_high.
  pose proof (scalar_exact_board_data_walk_routes (hart_csr h) (hart_priv h) tlb tlb_mid
    (bv_add (read_xreg h (bv_extract 15 5 raw)) (sext64 (bv_extract 20 12 raw)))
    pa_low AccLoad walk_low sys Hsingle Hsrc_low Hwalk_low) as Hroute_low.
  pose proof (scalar_exact_board_clint_translated_high_sig_word_pair_body
    (set_icache (set_tlb h tlb) ic) sys (bv_extract 20 12 raw) (bv_extract 15 5 raw)
    pa_low second walk_low walk_high tlb_mid tlb'
    Hmis Hactive_page Hplan Hsrc_low Hwidth_low Hwindow_low Haccept_low Hallow_low Hsrc_high
    Hallow_high Hwalk_low Hwalk_high Hroute_low Hroute_high
    Hpaging Hsatp Hstatus Hlegal) as Hword_body.
  change (scalar_exact_board_translated_range_pair_body sys (set_icache (set_tlb h tlb) ic)
    W8 (bv_extract 20 12 raw) (bv_extract 15 5 raw) tlb'
    (fun bytes data devices => exists vlow,
      bytes = word_to_le_bytes W4 vlow ++ word_to_le_bytes W4 (bv_zero_extend 64 (Z_to_bv 32 0x10001)) /\
      data = walk_low ++ (BusLoad pa_low W4 RData, BusOk vlow) ::
        walk_high ++ [(BusLoad scalar_sig_version_load_pa W4 RData, BusOk (bv_zero_extend 64 (Z_to_bv 32 0x10001)))] /\
      devices = [(BusLoad pa_low W4 RData, BusOk vlow); scalar_sig_version_load_txn])) in Hword_body.
  pose proof (scalar_exact_board_observed_translated_routed_fp_load_reflects sys h s
    (input_step_no i) raw Fp64 tlb ic tlb' _ fetch_txns fetched t_fetch waiting final final_mem trace
    Hopcode Hwidth Hfp Hexact Hwait Hnone Hmatching Hpaging Hsatp Hstatus Hlegal Heffective_pmm
    Hcoherent Hword_body Hrun) as Hround.
  cbv zeta in Hround.
  destruct Hround as (bytes & data & devices & (vlow & _ & Hdata & ->) &
    Hsource & Hprojection & Hwaiting & Hmemory & Houtcome & Hclock & Hnext & Hcontrols).
  set (retired := retire_to (write_freg (set_icache (set_tlb h tlb') ic)
    (bv_extract 7 5 raw) (scalar_fp_load_bytes_value Fp64 bytes)) (bv_add_Z (hart_pc h) 4)) in *.
  set (sys_final := scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys))) in *.
  assert (Hnext_boundary :
      scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys_final retired final).
  { split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm_machine)].
    split.
    - eapply rt_trans; [exact Hreach|].
      destruct Hclock as [[Hschedule _ _] _].
      exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
    - split; [|exact Hnext].
      change (icache_byte_matches_ram (sys_ram sys) ic).
      destruct Hmatching as (Hsource_fetch & Hfetch_bus & _).
      exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
        (sys_ram sys) fetch_txns 4 raw (decode32 raw) tlb ic (sys_ram sys)
        ltac:(split; [reflexivity | apply Z.le_refl]) Hcoherent Hsource_fetch Hfetch_bus)). }
  exists sys_final, retired, (mkHartMacroObservation HRetired (fetch_txns ++ data)).
  split; [exact Hmemory|]. split; [exact Hnext_boundary|].
  split; [exact Hsource|]. split; [now exists pa_low, vlow|].
  split; [now rewrite Hexit|exact Hclock].
Qed.

Theorem scalar_exact_board_observed_translated_clint_sig_fld_source_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_translated_clint_sig_fld_success_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hadmit Hrun.
  destruct (scalar_exact_board_observed_translated_clint_sig_fld_success
    initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Hadmit Hrun)
    as (sys' & h' & obs & Hmem & Hnext & Hsource & Hprojection & Hobs & Hclock).
  exists sys', h', obs. split; [exact Hmem|]. split; [exact Hnext|].
  destruct Hclock as [[Hsilent _ _] _].
  split; [split; [right; now exists sys|exact Hsilent]|exact Hobs].
Qed.
