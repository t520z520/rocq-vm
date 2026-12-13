(** * Source-labelled replay for raw FLD with translated CLINT low word and SIG version high word *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords MachineWord.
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
  ScalarAccessBoardExactPmaClintTranslatedSplitLoadHighSigSetup ScalarAccessBoardExactPmaTranslatedWordPairLoadBody ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_fp_clint_sig_load_success_case sys h : Prop :=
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
    (translation_active cs eff = false /\
      is_aligned va w = true /\
      scalar_clint_window va (width_bytes_Z w) /\
      ~ scalar_clint_native_register_rejected va w /\
      pmp_check (csr_pmp cs) eff va w AccLoad = true) \/
    (exists pa walk final_tlb,
      translation_active cs eff = true /\
      is_aligned va w = true /\
      translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa final_tlb) /\
      scalar_clint_window pa (width_bytes_Z w) /\
      ~ scalar_clint_native_register_rejected pa w /\
      pmp_check (csr_pmp cs) eff pa w AccLoad = true /\
      bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys)) \/
    (exists platform,
      fmt = Fp32 /\
      va = scalar_bare_sig_word_pa platform /\
      translation_active cs eff = false /\
      pmp_check (csr_pmp cs) eff va W4 AccLoad = true) \/
    (exists platform walk final_tlb,
      fmt = Fp32 /\
      is_aligned va W4 = true /\
      translation_active cs eff = true /\
      translate_addr_direct cfg cs tlb priv AccLoad va walk
        (TransOk (scalar_bare_sig_word_pa platform) final_tlb) /\
      pmp_check (csr_pmp cs) eff (scalar_bare_sig_word_pa platform) W4 AccLoad = true /\
      bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys)) \/
    (exists from_rom,
      translation_active cs eff = false /\
      scalar_exact_board_memory_read_range from_rom cs eff va (width_bytes w)) \/
    (exists from_rom pa walk final_tlb,
      translation_active cs eff = true /\
      scalar_virtual_ranges true va w = [(va, width_bytes w)] /\
      translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa final_tlb) /\
      scalar_exact_board_memory_read_range from_rom cs eff pa (width_bytes w) /\
      bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys)) \/
    (exists from_rom_low from_rom_high len second pa_low mid_tlb pa_high final_tlb walk_low walk_high,
      translation_active cs eff = true /\
      scalar_virtual_ranges true va w = [(va, len); second] /\
      translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
      scalar_exact_board_memory_read_range from_rom_low cs eff pa_low len /\
      translate_addr_direct cfg cs mid_tlb priv AccLoad (fst second) walk_high (TransOk pa_high final_tlb) /\
      scalar_exact_board_memory_read_range from_rom_high cs eff pa_high (snd second) /\
      bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
      bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys)) \/
    (exists second pa_low mid_tlb final_tlb walk_low walk_high,
      fmt = Fp64 /\
      translation_active cs eff = true /\
      is_aligned va W8 = false /\
      scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
      translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
      scalar_uniform_width pa_low 4%nat = W4 /\
      scalar_clint_window pa_low 4 /\
      ~ scalar_clint_native_register_rejected pa_low W4 /\
      pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true /\
      translate_addr_direct cfg cs mid_tlb priv AccLoad (fst second) walk_high
        (TransOk scalar_sig_version_load_pa final_tlb) /\
      pmp_check (csr_pmp cs) eff scalar_sig_version_load_pa W4 AccLoad = true /\
      bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
      bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys)).

Definition scalar_exact_board_source_raw_fp_clint_sig_load_success_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_fp_clint_sig_load_success_case sys h.

Theorem scalar_exact_board_source_raw_fp_clint_sig_load_success_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_fp_clint_sig_load_success_case sys h ->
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
  assert (Hsplit_misaligned : forall len second,
    scalar_virtual_ranges true (bv_add (read_xreg h rs) (sext64 imm)) w =
      [(bv_add (read_xreg h rs) (sext64 imm), len); second] ->
    is_aligned (bv_add (read_xreg entry rs) (sext64 imm)) w = false).
  { intros len second Hplan.
    change (is_aligned (bv_add (read_xreg h rs) (sext64 imm)) w = false).
    destruct (is_aligned (bv_add (read_xreg h rs) (sext64 imm)) w) eqn:Halign;
      [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned _ w true Halign) in Hplan.
    discriminate. }
  assert (Hexists : exists final_tlb result,
    scalar_exact_board_translated_range_pair_body sys entry w imm rs final_tlb result).
  { destruct Hroute as [(Hactive & Halign & Hwindow & Haccept & Hallow) | Hroute].
    - eexists tlb, _.
      exact (scalar_exact_board_bare_clint_aligned_load_body entry sys w imm rs
        Hwindow Haccept Halign Hactive Hallow Hpaging Hsatp Hstatus Hpmp).
    - destruct Hroute as [(pa & walk & final_tlb & Hactive & Halign & Htranslate &
        Hwindow & Haccept & Hallow & Hwalk) | Hroute].
      { eexists final_tlb, _.
        exact (scalar_exact_board_translated_aligned_clint_load_provider entry sys w imm rs
          pa walk final_tlb Hwindow Haccept Halign Hactive Htranslate Hallow Hsingle
          Hwalk Hpaging Hsatp Hstatus Hpmp). }
      destruct Hroute as [(platform & -> & Hva & Hactive & Hallow) | Hroute].
      { eexists tlb, _.
        exact (scalar_exact_board_bare_sig_word_load_body entry sys platform imm rs
          Hva Hactive Hallow Hpaging Hsatp Hstatus Hpmp). }
      destruct Hroute as [(platform & walk & final_tlb & -> & Halign & Hactive &
        Htranslate & Hallow & Hwalk) | Hroute].
      { destruct platform.
        - eexists final_tlb, _.
          exact (scalar_exact_board_translated_aligned_sig_platform_load_body entry sys imm rs
            walk final_tlb Halign Hactive Htranslate Hallow Hsingle Hwalk Hpaging Hsatp Hstatus Hpmp).
        - eexists final_tlb, _.
          exact (scalar_exact_board_translated_aligned_sig_load_body entry sys imm rs
            walk final_tlb Halign Hactive Htranslate Hallow Hsingle Hwalk Hpaging Hsatp Hstatus Hpmp). }
      destruct Hroute as [(from_rom & Hactive & Hrange) |
        [(from_rom & pa & walk & final_tlb & Hactive & Hplan & Htranslate & Hrange & Hwalk) |
         [(from_rom_low & from_rom_high & len & second & pa_low & mid_tlb & pa_high & final_tlb
          & walk_low & walk_high & Hactive & Hplan & Hlow & Hrange_low & Hhigh & Hrange_high
          & Hwalk_low & Hwalk_high) |
          (second & pa_low & mid_tlb & final_tlb & walk_low & walk_high
          & Hfmt & Hactive & Hmis & Hplan & Hlow & Hwidth_low & Hwindow_low & Hnative_low & Hallow_low
          & Hhigh & Hallow_high & Hwalk_low & Hwalk_high)]]].
      + eexists tlb, _.
        exact (scalar_exact_board_bare_single_memory_load_body from_rom entry sys w imm rs
          Hactive Hrange Hsingle Hpaging Hsatp Hstatus Hpmp).
      + eexists final_tlb, _.
        exact (scalar_exact_board_translated_single_memory_load_body from_rom entry sys w imm rs
          pa walk final_tlb Hplan Hactive Htranslate Hrange Hsingle Hwalk Hpaging Hsatp Hstatus Hpmp).
      +
        pose proof (scalar_exact_board_data_walk_routes _ _ _ _ _ _ AccLoad _ sys
          Hsingle Hlow Hwalk_low) as Hroute_low.
        pose proof (scalar_exact_board_data_walk_routes _ _ _ _ _ _ AccLoad _ sys
          Hsingle Hhigh Hwalk_high) as Hroute_high.
        pose proof (Hsplit_misaligned _ _ Hplan) as Hmis.
        eexists final_tlb, _.
        exact (scalar_exact_board_translated_two_memory_ranges_body_width
          from_rom_low from_rom_high entry sys imm rs pa_low pa_high w len second walk_low walk_high mid_tlb final_tlb
          Hmis Hactive Hplan Hlow Hrange_low Hhigh Hrange_high Hsingle
          Hwalk_low Hwalk_high Hroute_low Hroute_high Hpaging Hsatp Hstatus Hpmp).
      +
        subst fmt. unfold w. cbn [scalar_fp_access_width].
        pose proof (scalar_exact_board_data_walk_routes _ _ _ _ _ _ AccLoad _ sys
          Hsingle Hlow Hwalk_low) as Hroute_low.
        pose proof (scalar_exact_board_data_walk_routes _ _ _ _ _ _ AccLoad _ sys
          Hsingle Hhigh Hwalk_high) as Hroute_high.
        pose proof (scalar_exact_board_clint_translated_high_sig_word_pair_body
          entry sys imm rs pa_low second walk_low walk_high mid_tlb final_tlb
          Hmis Hactive Hplan Hlow Hwidth_low Hwindow_low Hnative_low Hallow_low
          Hhigh Hallow_high Hwalk_low Hwalk_high Hroute_low Hroute_high
          Hpaging Hsatp Hstatus Hpmp) as Hword_body.
        change (scalar_exact_board_translated_range_pair_body sys entry W8 imm rs final_tlb
          (fun bytes data devices => exists vlow,
            bytes = word_to_le_bytes W4 vlow ++ word_to_le_bytes W4
              (bv_zero_extend 64 (Z_to_bv 32 0x10001)) /\
            data = walk_low ++ (BusLoad pa_low W4 RData, BusOk vlow) ::
              walk_high ++ [(BusLoad scalar_sig_version_load_pa W4 RData,
                BusOk (bv_zero_extend 64 (Z_to_bv 32 0x10001)))] /\
            devices = [(BusLoad pa_low W4 RData, BusOk vlow); scalar_sig_version_load_txn]))
          in Hword_body.
        eexists final_tlb, _. exact Hword_body. }
  destruct Hexists as (final_tlb & result & Hbody).
  destruct (@scalar_exact_board_observed_translated_routed_fp_load_reflects SailFloatOps
    sys h s (input_step_no i) raw fmt tlb ic final_tlb _ fetch_txns fetched t_fetch
    waiting final final_mem trace Hopcode Hwidth Hfs Hboundary Hwait Hnone Hmatch
    Hpaging Hsatp Hstatus Hpmp Heffective_pmm Hcoherent Hbody Hfixed)
    as (bytes & data & devices & Hdata & Hlabel & Hprojection & Hwaiting & Hmem
      & Hobserved & Hclock & Hexact & Hcontrols).
  set (retired := retire_to (write_freg (set_icache (set_tlb h final_tlb) ic)
    rd (scalar_fp_load_bytes_value fmt bytes)) (bv_add_Z (hart_pc h) 4)) in *.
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

Theorem scalar_exact_board_source_raw_fp_clint_sig_load_success_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_clint_sig_load_success_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_fp_clint_sig_load_success_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
