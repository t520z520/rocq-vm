(** * Source-labelled replay for raw FLD with a translated memory read followed by a CLINT word *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Platform Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  MacroSchedule ICacheBoundary ScalarAccessPointerMask ScalarAccessAlignedVirtualLoad
  ScalarAccessFpLoadExecution ScalarAccessRawFpMemoryEncoding
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaKnownSourceFetchMatch ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardExactPmaObservedFpTranslatedRoutedLoad
  ScalarAccessBoardExactPmaBareSingleMemoryLoadBody ScalarAccessBoardExactPmaTranslatedSingleMemoryLoadBody
  ScalarAccessBoardExactPmaTranslatedTwoMemoryRangesBodyWidth ScalarAccessBoardExactPmaTranslatedRangePairLoadBody
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaBareClintLoadBody ScalarAccessBoardExactPmaTranslatedAlignedClintLoadProvider
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaBareSigWordLoadBody
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadBody
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformLoadBody
  ScalarAccessBoardExactPmaFpSplitLoadBody ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighSigSuccessBody
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedWordPairLoadBody
  ScalarAccessBoardExactPmaTranslatedRamLowClintHighLoadSetup
  ScalarAccessBoardExactPmaTranslatedRomLowClintHighLoadSetup.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_fp_memory_low_clint_high_load_success_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists raw fetch_txns tlb ic fmt,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    bv_extract 0 7 raw = Z_to_bv 7 0x07 /\
    bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt /\
    let rs := bv_extract 15 5 raw in
    let imm := bv_extract 20 12 raw in
    let w := scalar_fp_access_width fmt in
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccLoad in
    exists from_rom second pa_low pa_high mid_tlb final_tlb walk_low walk_high,
      fmt = Fp64 /\
      translation_active cs eff = true /\
      is_aligned va W8 = false /\
      scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
      translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
      scalar_exact_board_memory_read_range from_rom cs eff pa_low 4 /\
      pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true /\
      translate_addr_direct cfg cs mid_tlb priv AccLoad (fst second) walk_high
        (TransOk pa_high final_tlb) /\
      scalar_clint_window pa_high 4 /\
      ~ scalar_clint_native_register_rejected pa_high W4 /\
      pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true /\
      bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
      bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys).

Definition scalar_exact_board_source_raw_fp_memory_low_clint_high_load_success_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_fp_memory_low_clint_high_load_success_case sys h.

Theorem scalar_exact_board_source_raw_fp_memory_low_clint_high_load_success_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_fp_memory_low_clint_high_load_success_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros [(Hreach & Hcoherent & Hboundary) HpmmM] Hexit Htick Hcase Hrun.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Haligned & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct Hcase
    as (Hwait & Hnone & Hfs & raw & fetch_txns & tlb & ic & fmt
      & Hfetch & Hbus & Hopcode & Hwidth & Hroute).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s fetch_txns raw tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  assert (Heffective_pmm : scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccLoad)).
  { apply Hpmm. intros _. exact HpmmM. }
  set (rs := bv_extract 15 5 raw).
  set (rd := bv_extract 7 5 raw).
  set (imm := bv_extract 20 12 raw).
  set (w := scalar_fp_access_width fmt).
  set (entry := set_icache (set_tlb h tlb) ic).
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  destruct Hroute as (from_rom & second & pa_low & pa_high & mid_tlb & final_tlb
    & walk_low & walk_high & -> & Hactive & Hmis & Hplan & Hlow & Hrange
    & Hlowpmp & Hhigh & Hwindow & Haccept & Hallow & Hwalk_low & Hwalk_high).
  unfold w in *. cbn [scalar_fp_access_width] in *.
  pose proof (scalar_exact_board_data_walk_routes _ _ _ _ _ _ AccLoad _ sys
    Hsingle Hlow Hwalk_low) as Hroute_low.
  pose proof (scalar_exact_board_data_walk_routes _ _ _ _ _ _ AccLoad _ sys
    Hsingle Hhigh Hwalk_high) as Hroute_high.
  assert (Hbody : scalar_exact_board_translated_word_pair_body sys entry imm rs final_tlb
    (fun bytes data devices => exists reads_low vhigh,
      bytes = mem_read_bytes (scalar_exact_board_read_image from_rom sys) pa_low 4 ++
        word_to_le_bytes W4 vhigh /\
      data = (walk_low ++ reads_low) ++
        (walk_high ++ [(BusLoad pa_high W4 RData, BusOk vhigh)]) /\
      devices = [(BusLoad pa_high W4 RData, BusOk vhigh)])).
  { destruct from_rom as [|]; cbn [scalar_exact_board_memory_read_range] in Hrange.
    - destruct Hrange as [Hrom_pma Hrange_low].
      unfold sail_physical_byte_range in Hrange_low.
      apply bool_decide_eq_true_1 in Hrange_low.
      change (0x1000 <= bv_unsigned pa_low /\ bv_unsigned pa_low + 4 <= 0x2000)
        in Hrange_low.
      destruct Hrange_low as [Hlo Hhi].
      pose proof (scalar_exact_board_translated_rom_low_clint_high_word_pair_body
        entry sys imm rs pa_low pa_high second walk_low walk_high mid_tlb final_tlb
        Hmis Hactive Hplan Hlow Hlowpmp Hlo Hhi Hsingle Hhigh Hwindow Haccept Hallow
        Hwalk_low Hwalk_high Hroute_high Hpaging Hsatp Hstatus Hpmp) as Hpair.
      exact Hpair.
    - destruct Hrange as [Hallow_low Hrange_low].
      pose proof (scalar_exact_board_translated_ram_low_clint_high_word_pair_body
        entry sys imm rs pa_low pa_high second walk_low walk_high mid_tlb final_tlb
        Hmis Hactive Hplan Hlow Hallow_low Hrange_low Hsingle Hhigh Hwindow Haccept Hallow
        Hwalk_low Hwalk_high Hroute_high Hpaging Hsatp Hstatus Hpmp) as Hpair.
      exact Hpair. }
  destruct (@scalar_exact_board_observed_translated_routed_fp_load_reflects SailFloatOps
    sys h s (input_step_no i) raw Fp64 tlb ic final_tlb _ fetch_txns fetched t_fetch
    waiting final final_mem trace Hopcode Hwidth Hfs Hboundary Hwait Hnone Hmatch
    Hpaging Hsatp Hstatus Hpmp Heffective_pmm Hcoherent Hbody Hfixed)
    as (bytes & data & devices & Hdata & Hlabel & Hprojection & Hwaiting & Hmem
      & Hobserved & Hclock & Hexact & Hcontrols).
  set (retired := retire_to (write_freg (set_icache (set_tlb h final_tlb) ic)
    rd (scalar_fp_load_bytes_value Fp64 bytes)) (bv_add_Z (hart_pc h) 4)) in *.
  set (sys_final := scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys))) in *.
  exists sys_final, retired, (mkHartMacroObservation HRetired (fetch_txns ++ data)).
  split; [exact Hmem|].
  destruct Hclock as [[Hsilent _ _] _].
  split.
  - split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM)].
    split.
    + eapply rt_trans; [exact Hreach|].
      exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hsilent).
    + split; [|exact Hexact].
      change (icache_byte_matches_ram (sys_ram sys) ic).
      exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
        (sys_ram sys) fetch_txns 4 raw (decode32 raw) tlb ic (sys_ram sys)
        ltac:(lia) Hcoherent Hfetch Hbus)).
  - split; [split; [right; now exists sys|exact Hsilent]|now rewrite Hexit].
Qed.

Theorem scalar_exact_board_source_raw_fp_memory_low_clint_high_load_success_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_memory_low_clint_high_load_success_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_fp_memory_low_clint_high_load_success_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
