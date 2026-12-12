(** * Source replay for a compressed FP load served by memory, CLINT, or high SIG *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import PMP.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailRun
  SailMacro
  SailPhysicalBus
  SailScalarPhysicalBus
  ScalarAccessBoardExactPmaBoundary
  BoundaryOutcomeAgreement
  SeqMacroOutcome.

From RocqVM.ISA Require Import Decode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.
Open Scope Z_scope.
Import ListNotations.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighSigSuccessBody
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedHighSigGeometry
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighSuccessRoute
  ScalarAccessBoardExactPmaTranslatedClintClintFldBody
  ScalarAccessBoardExactPmaTranslatedBootRomLoadSource
  ScalarAccessBoardExactPmaTranslatedRamLowClintHighLoadSetup
  ScalarAccessBoardExactPmaTranslatedRomLowClintHighLoadSetup
  ScalarAccessBoardExactPmaBareClintLoadBody
  ScalarAccessBoardExactPmaTranslatedAlignedClintLoadProvider
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaTranslatedFirstWordGeometry
  ScalarAccessBoardExactPmaTranslatedTwoMemoryRangesBodyWidth
  ScalarAccessBoardExactPmaTranslatedSingleMemoryLoadBody
  ScalarAccessBoardExactPmaBareSingleMemoryLoadBody
  ScalarAccessBoardExactPmaRvcFpRoutedLoadFromBody
  ScalarAccessFpLoadExecution
  MacroSchedule SailMacroOutcome
  ScalarAccessBoardExactPmaKnownCompressedSourceFetchMatch
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaFetchCoherence
  ICacheBoundary
  ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaTranslatedRangePairLoadBody
  ScalarAccessPointerMask ScalarAccessBoardExactPmaTranslatedRangePairLoadBody
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessAlignedVirtualLoad ScalarAccessBoardExactPmaFpSplitLoadBody.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_rvc_fp_served_load_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists half fetch_txns tlb ic rs rd (imm : bv 12),
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    decode16 half = Some (I_FLoad Fp64 rd rs (sext64 imm)) /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccLoad in
    (translation_active cs eff = false /\
      is_aligned va W8 = true /\
      scalar_clint_window va (width_bytes_Z W8) /\
      ~ scalar_clint_native_register_rejected va W8 /\
      pmp_check (csr_pmp cs) eff va W8 AccLoad = true) \/
    (exists pa walk final_tlb,
      translation_active cs eff = true /\
      is_aligned va W8 = true /\
      translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa final_tlb) /\
      scalar_clint_window pa (width_bytes_Z W8) /\
      ~ scalar_clint_native_register_rejected pa W8 /\
      pmp_check (csr_pmp cs) eff pa W8 AccLoad = true /\
      bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys)) \/
    (exists from_rom second pa_low mid_tlb pa_high final_tlb walk_low walk_high,
      translation_active cs eff = true /\
      scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
      translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
      scalar_exact_board_memory_read_range from_rom cs eff pa_low 4 /\
      translate_addr_direct cfg cs mid_tlb priv AccLoad (fst second) walk_high (TransOk pa_high final_tlb) /\
      range_contains sail_sig_base sail_sig_size pa_high W4 = true /\
      pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true /\
      bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
      bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys)) \/
    (exists from_rom second pa_low mid_tlb pa_high final_tlb walk_low walk_high,
      translation_active cs eff = true /\
      scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
      translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
      scalar_exact_board_memory_read_range from_rom cs eff pa_low 4 /\
      translate_addr_direct cfg cs mid_tlb priv AccLoad (fst second) walk_high (TransOk pa_high final_tlb) /\
      scalar_clint_window pa_high 4 /\
      ~ scalar_clint_native_register_rejected pa_high W4 /\
      pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true /\
      bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
      bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys)) \/
    (exists second pa_low mid_tlb pa_high final_tlb walk_low walk_high,
      translation_active cs eff = true /\
      scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
      translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
      scalar_uniform_width pa_low 4 = W4 /\
      scalar_clint_window pa_low 4 /\
      ~ scalar_clint_native_register_rejected pa_low W4 /\
      pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true /\
      translate_addr_direct cfg cs mid_tlb priv AccLoad (fst second) walk_high (TransOk pa_high final_tlb) /\
      (((pa_high = scalar_sig_version_load_pa /\ pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true) \/
        (pa_high = scalar_boot_rom_load_pa /\ pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true) \/
        scalar_exact_board_memory_read_range false cs eff pa_high 4) \/
       (scalar_clint_window pa_high 4 /\ ~ scalar_clint_native_register_rejected pa_high W4 /\
        pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true)) /\
      bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
      bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys)) \/
    (exists from_rom,
      translation_active cs eff = false /\
      scalar_exact_board_memory_read_range from_rom cs eff va (width_bytes W8)) \/
    (exists from_rom pa walk final_tlb,
      translation_active cs eff = true /\
      scalar_virtual_ranges true va W8 = [(va, width_bytes W8)] /\
      translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa final_tlb) /\
      scalar_exact_board_memory_read_range from_rom cs eff pa (width_bytes W8) /\
      bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys)) \/
    (exists from_rom_low from_rom_high len second pa_low mid_tlb pa_high final_tlb walk_low walk_high,
      translation_active cs eff = true /\
      scalar_virtual_ranges true va W8 = [(va, len); second] /\
      translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
      scalar_exact_board_memory_read_range from_rom_low cs eff pa_low len /\
      translate_addr_direct cfg cs mid_tlb priv AccLoad (fst second) walk_high (TransOk pa_high final_tlb) /\
      scalar_exact_board_memory_read_range from_rom_high cs eff pa_high (snd second) /\
      bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
      bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys)).

Definition scalar_exact_board_source_rvc_fp_served_load_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_rvc_fp_served_load_case sys h.

Theorem scalar_exact_board_source_rvc_fp_served_load_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_rvc_fp_served_load_case sys h ->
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
    as (Hwait & Hnone & Hfs & half & fetch_txns & tlb & ic & rs & rd & imm
      & Hfetch & Hbus & Hdecode16 & Hroute).
  destruct (scalar_exact_board_sampled_compressed_fetch_match_known_schedule
    sys h s fetch_txns half tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  assert (Heffective_pmm : scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccLoad)).
  { apply Hpmm. intros _. exact HpmmM. }
  set (entry := set_icache (set_tlb h tlb) ic).
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  assert (Hsplit_misaligned : forall len second,
    scalar_virtual_ranges true (bv_add (read_xreg h rs) (sext64 imm)) W8 =
      [(bv_add (read_xreg h rs) (sext64 imm), len); second] ->
    is_aligned (bv_add (read_xreg entry rs) (sext64 imm)) W8 = false).
  { intros len second Hplan.
    change (is_aligned (bv_add (read_xreg h rs) (sext64 imm)) W8 = false).
    destruct (is_aligned (bv_add (read_xreg h rs) (sext64 imm)) W8) eqn:Halign;
      [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned _ W8 true Halign) in Hplan.
    discriminate. }
  assert (Hexists : exists final_tlb result,
    scalar_exact_board_translated_range_pair_body sys entry W8 imm rs final_tlb result).
  { destruct Hroute as [(Hactive & Halign & Hwindow & Haccept & Hallow) | Hroute].
    - eexists tlb, _.
      exact (scalar_exact_board_bare_clint_aligned_load_body entry sys W8 imm rs
        Hwindow Haccept Halign Hactive Hallow Hpaging Hsatp Hstatus Hpmp).
    - destruct Hroute as [(pa & walk & final_tlb & Hactive & Halign & Htranslate &
        Hwindow & Haccept & Hallow & Hwalk) | Hroute].
      { eexists final_tlb, _.
        exact (scalar_exact_board_translated_aligned_clint_load_provider entry sys W8 imm rs
          pa walk final_tlb Hwindow Haccept Halign Hactive Htranslate Hallow Hsingle
          Hwalk Hpaging Hsatp Hstatus Hpmp). }
      destruct Hroute as [(from_rom & second & pa_low & mid_tlb & pa_high & final_tlb
        & walk_low & walk_high & Hactive & Hplan & Hlow & Hrange_low & Hhigh
        & Hsig & Hallow & Hwalk_low & Hwalk_high) | Hroute].
      { pose proof (scalar_exact_board_translated_high_sig_version_address
          cfg (hart_csr h) mid_tlb (hart_priv h) AccLoad _ 4%nat second
          walk_high pa_high final_tlb Hplan Hhigh Hsig) as Hpa.
        subst pa_high.
        pose proof (scalar_exact_board_data_walk_routes _ _ _ _ _ _ AccLoad _ sys
          Hsingle Hlow Hwalk_low) as Hroute_low.
        pose proof (scalar_exact_board_data_walk_routes _ _ _ _ _ _ AccLoad _ sys
          Hsingle Hhigh Hwalk_high) as Hroute_high.
        pose proof (Hsplit_misaligned _ _ Hplan) as Hmis.
        eexists final_tlb, _.
        exact (scalar_exact_board_translated_memory_low_high_sig_success_body
          from_rom entry sys imm rs pa_low second walk_low walk_high mid_tlb final_tlb
          Hmis Hactive Hplan Hlow Hrange_low Hhigh Hallow Hsingle
          Hwalk_low Hwalk_high Hroute_low Hroute_high Hpaging Hsatp Hstatus Hpmp). }
      destruct Hroute as [(from_rom & second & pa_low & mid_tlb & pa_high & final_tlb
        & walk_low & walk_high & Hactive & Hplan & Hlow & Hrange_low & Hhigh
        & Hwindow & Haccept & Hallow & Hwalk_low & Hwalk_high) | Hroute].
      { pose proof (scalar_exact_board_data_walk_routes _ _ _ _ _ _ AccLoad _ sys
          Hsingle Hhigh Hwalk_high) as Hroute_high.
        pose proof (Hsplit_misaligned _ _ Hplan) as Hmis.
        destruct from_rom; destruct Hrange_low as [Hallow_low Hrange_low].
        - pose proof (scalar_exact_board_translated_first_word_page_offset
            cfg (hart_csr h) (hart_priv h) AccLoad tlb _ W8 second walk_low pa_low mid_tlb
            Hplan Hlow) as Hoffset.
          assert (Hpa4 : bv_unsigned pa_low mod 4 = 0).
          { rewrite (Znumtheory.Zmod_div_mod 4 4096)
              by (try lia; exists 1024; reflexivity).
            now rewrite Hoffset. }
          assert (Hwidth : scalar_uniform_width pa_low 4 = W4).
          { unfold scalar_uniform_width.
            assert (Hpa4eq : (bv_unsigned pa_low mod 4 =? 0) = true) by now apply Z.eqb_eq.
            change ((if (bv_unsigned pa_low mod 8 =? 0) && false then W8
              else if (bv_unsigned pa_low mod 4 =? 0) && true then W4
              else if (bv_unsigned pa_low mod 2 =? 0) && true then W2 else W1) = W4).
            now rewrite Bool.andb_false_r, Hpa4eq. }
          unfold scalar_physical_checks in Hallow_low.
          assert (Hnative : scalar_aligned_odd_range pa_low 4 = false).
          { unfold scalar_aligned_odd_range. apply Bool.andb_false_r. }
          rewrite Hnative, Hwidth in Hallow_low.
          change (scalar_first_denied
            [(bv_add_Z pa_low 0, W4, pmp_check (csr_pmp (hart_csr h))
              (effective_priv (hart_csr h) (hart_priv h) AccLoad)
              (bv_add_Z pa_low 0) W4 AccLoad)] = None) in Hallow_low.
          rewrite bv_add_Z_0 in Hallow_low.
          cbn [scalar_first_denied] in Hallow_low.
          assert (Hword : pmp_check (csr_pmp (hart_csr h))
            (effective_priv (hart_csr h) (hart_priv h) AccLoad) pa_low W4 AccLoad = true).
          { destruct (pmp_check (csr_pmp (hart_csr h))
              (effective_priv (hart_csr h) (hart_priv h) AccLoad) pa_low W4 AccLoad);
              [reflexivity | discriminate]. }
          unfold sail_physical_byte_range in Hrange_low.
          apply bool_decide_eq_true_1 in Hrange_low.
          change (0x1000 <= bv_unsigned pa_low /\ bv_unsigned pa_low + 4 <= 0x2000) in Hrange_low.
          destruct Hrange_low as [Hlo Hhi].
          eexists final_tlb, _.
          exact (scalar_exact_board_translated_rom_low_clint_high_word_pair_body
            entry sys imm rs pa_low pa_high second walk_low walk_high mid_tlb final_tlb
            Hmis Hactive Hplan Hlow Hword Hlo Hhi Hsingle Hhigh Hwindow Haccept Hallow
            Hwalk_low Hwalk_high Hroute_high Hpaging Hsatp Hstatus Hpmp).
        - eexists final_tlb, _.
          exact (scalar_exact_board_translated_ram_low_clint_high_word_pair_body
            entry sys imm rs pa_low pa_high second walk_low walk_high mid_tlb final_tlb
            Hmis Hactive Hplan Hlow Hallow_low Hrange_low Hsingle Hhigh Hwindow Haccept Hallow
            Hwalk_low Hwalk_high Hroute_high Hpaging Hsatp Hstatus Hpmp). }
      destruct Hroute as [(second & pa_low & mid_tlb & pa_high & final_tlb
        & walk_low & walk_high & Hactive & Hplan & Hlow & Hwidth & Hwindow & Haccept
        & Hallow & Hhigh & Hhigh_range & Hwalk_low & Hwalk_high) | Hroute].
      { pose proof (scalar_exact_board_data_walk_routes _ _ _ _ _ _ AccLoad _ sys
          Hsingle Hlow Hwalk_low) as Hroute_low.
        pose proof (scalar_exact_board_data_walk_routes _ _ _ _ _ _ AccLoad _ sys
          Hsingle Hhigh Hwalk_high) as Hroute_high.
        pose proof (Hsplit_misaligned _ _ Hplan) as Hmis.
        destruct Hhigh_range as [Hmemory | (Hwindow_high & Haccept_high & Hallow_high)].
        - eexists final_tlb, _.
          exact (scalar_exact_board_clint_translated_first_load_high_success_route_body
            entry sys imm rs pa_low pa_high second walk_low walk_high mid_tlb final_tlb
            Hmis Hactive Hplan Hlow Hwidth Hwindow Haccept Hallow Hhigh
            ltac:(destruct Hmemory as [Hsig | [Hrom | (Hramcheck & Hramrange)]];
              [exact (or_introl Hsig) | exact (or_intror (or_introl Hrom)) |
               exact (or_intror (or_intror (conj Hramcheck (conj Hramrange Hsingle))))])
            Hwalk_low Hwalk_high Hroute_low Hroute_high Hpaging Hsatp Hstatus Hpmp).
        - eexists final_tlb, _.
          exact (scalar_exact_board_clint_translated_split_load_success_body
            entry sys imm rs pa_low pa_high second walk_low walk_high mid_tlb final_tlb
            Hmis Hactive Hplan Hlow Hwidth Hwindow Haccept Hallow Hhigh
            Hwindow_high Haccept_high Hallow_high Hwalk_low Hwalk_high Hroute_low Hroute_high
            Hpaging Hsatp Hstatus Hpmp). }
      destruct Hroute as [(from_rom & Hactive & Hrange) |
        [(from_rom & pa & walk & final_tlb & Hactive & Hplan & Htranslate & Hrange & Hwalk) |
         (from_rom_low & from_rom_high & len & second & pa_low & mid_tlb & pa_high & final_tlb
          & walk_low & walk_high & Hactive & Hplan & Hlow & Hrange_low & Hhigh & Hrange_high
          & Hwalk_low & Hwalk_high)]].
      + eexists tlb, _.
        exact (scalar_exact_board_bare_single_memory_load_body from_rom entry sys W8 imm rs
          Hactive Hrange Hsingle Hpaging Hsatp Hstatus Hpmp).
      + eexists final_tlb, _.
        exact (scalar_exact_board_translated_single_memory_load_body from_rom entry sys W8 imm rs
          pa walk final_tlb Hplan Hactive Htranslate Hrange Hsingle Hwalk Hpaging Hsatp Hstatus Hpmp).
      +
        pose proof (scalar_exact_board_data_walk_routes _ _ _ _ _ _ AccLoad _ sys
          Hsingle Hlow Hwalk_low) as Hroute_low.
        pose proof (scalar_exact_board_data_walk_routes _ _ _ _ _ _ AccLoad _ sys
          Hsingle Hhigh Hwalk_high) as Hroute_high.
        pose proof (Hsplit_misaligned _ _ Hplan) as Hmis.
        eexists final_tlb, _.
        exact (scalar_exact_board_translated_two_memory_ranges_body_width
          from_rom_low from_rom_high entry sys imm rs pa_low pa_high W8 len second walk_low walk_high mid_tlb final_tlb
          Hmis Hactive Hplan Hlow Hrange_low Hhigh Hrange_high Hsingle
          Hwalk_low Hwalk_high Hroute_low Hroute_high Hpaging Hsatp Hstatus Hpmp). }
  destruct Hexists as (final_tlb & result & Hbody).
  destruct (@scalar_exact_board_rvc_fp_routed_load_from_body SailFloatOps
    sys h s (input_step_no i) half rs rd imm tlb ic final_tlb _ fetch_txns fetched t_fetch
    waiting final final_mem trace Hdecode16 Hfs Hboundary Hwait Hnone Hmatch
    Hpaging Hsatp Hstatus Hpmp Heffective_pmm Hcoherent Hbody Hfixed)
    as (bytes & data & devices & Hdata & Hlabel & Hprojection & Hwaiting & Hmem
      & Hobserved & Hclock & Hexact & Hcontrols).
  set (retired := retire_to (write_freg (set_icache (set_tlb h final_tlb) ic)
    rd (scalar_fp_load_bytes_value Fp64 bytes)) (bv_add_Z (hart_pc h) 2)) in *.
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
        (sys_ram sys) fetch_txns 2 (zext32 half) (decode16 half) tlb ic (sys_ram sys)
        ltac:(lia) Hcoherent Hfetch Hbus)).
  - split; [split; [right; now exists sys|exact Hsilent]|now rewrite Hexit].
Qed.

Theorem scalar_exact_board_source_rvc_fp_served_load_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_rvc_fp_served_load_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_rvc_fp_served_load_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
