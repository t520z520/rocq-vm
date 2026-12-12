(** Source replay for FLW and FLD spanning two translated virtual ranges. *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro SailMacroOutcome SailPhysicalBus SailScalarPhysicalBus
  SeqMacroOutcome ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaTranslatedFirstW8LoadRoute
  ScalarAccessBoardExactPmaTranslatedHighW8LoadRoute
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighAccessFaultRoute
  ScalarAccessBoardExactPmaSourceRawFpTranslatedClintLowHighLoadAccessFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpClintLowRomHighLoadSuccessSchedule
  ScalarAccessBoardExactPmaTranslatedFirstFpLoadRoute
  ScalarAccessBoardExactPmaTranslatedHighFpLoadRoute
  ScalarAccessBoardExactPmaTranslatedW8LoadRouteCases
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighW8FaultBody
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedBootRomLoadSource
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaSourceRawFpTranslatedFirstLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpLoadFirstTranslationTrap
  ScalarAccessBoardExactPmaSourceRawFpServedLoadSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedMemoryLowHighLoadTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedMemoryLowHighLoadAccessFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedClintLowHighLoadTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpMemoryLowSigHighLoadSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawFpMemoryLowClintHighLoadSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawFpClintSigLoadSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawFpClintRamLoadSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawFpClintClintLoadSuccessSchedule
  ScalarAccessRawFpMemoryEncoding ScalarAccessFpLoadExecution ScalarAccessAlignedVirtualLoad
  ScalarAccessFaultAddress ScalarAccessSourceGeometry
  ScalarAccessBoardExactPmaBoundary BoundaryOutcomeAgreement ICacheBoundary MacroSchedule
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaMixedRawDataTrapReplay.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Local Lemma memory_first_word_pmp cs priv tlb va second walk pa tlb' from_rom :
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  scalar_exact_board_memory_read_range from_rom cs (effective_priv cs priv AccLoad) pa 4 ->
  pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa W4 AccLoad = true.
Proof.
  intros Hplan Hwalk Hrange.
  pose proof (scalar_direct_translation_page_offset cfg cs priv AccLoad tlb va walk pa tlb' Hwalk) as Hoff.
  assert (Hoffset : bv_unsigned va mod 4096 = 4092).
  { unfold scalar_virtual_ranges in Hplan. cbn [andb] in Hplan.
    destruct (4096 - bv_unsigned va mod 4096 <? Z.of_nat (width_bytes W8))
      eqn:Hspill; [|discriminate].
    apply Z.ltb_lt in Hspill.
    assert (Hlen : Z.to_nat (4096 - bv_unsigned va mod 4096) = 4%nat) by congruence.
    apply (f_equal Z.of_nat) in Hlen. rewrite Z2Nat.id in Hlen by lia. lia. }
  assert (Hpa : bv_unsigned pa mod 4 = 0).
  { rewrite (Znumtheory.Zmod_div_mod 4 4096) by (try lia; exists 1024; reflexivity).
    now rewrite Hoff, Hoffset. }
  assert (Hwidth : scalar_uniform_width pa 4 = W4).
  { unfold scalar_uniform_width. change (Z.of_nat 4 mod 8 =? 0) with false.
    rewrite Bool.andb_false_r, Hpa. reflexivity. }
  assert (Hnatural : scalar_aligned_odd_range pa 4 = false).
  { unfold scalar_aligned_odd_range. apply Bool.andb_false_r. }
  destruct from_rom; destruct Hrange as (Hchecks & _);
    unfold scalar_physical_checks in Hchecks; rewrite Hnatural, Hwidth in Hchecks;
    change (scalar_first_denied
      [(bv_add_Z pa 0, W4,
        pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) (bv_add_Z pa 0) W4 AccLoad)] = None) in Hchecks;
    rewrite bv_add_Z_0 in Hchecks;
    destruct (pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa W4 AccLoad);
    try discriminate; reflexivity.
Qed.

Definition scalar_exact_board_source_raw_fp_split_load_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists raw fetch_txns tlb ic fmt len second,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    bv_extract 0 7 raw = Z_to_bv 7 0x07 /\
    bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt /\
    let rs := bv_extract 15 5 raw in
    let imm := bv_extract 20 12 raw in
    let w := scalar_fp_access_width fmt in
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccLoad) = true /\
    scalar_virtual_ranges true va w = [(va, len); second].

Definition scalar_exact_board_source_raw_fp_split_load_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) ->
    scalar_exact_board_source_raw_fp_split_load_case sys h.

Theorem scalar_exact_board_source_raw_fp_split_load_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_raw_fp_split_load_case sys h ->
  sail_macro_step (sail_scalar_physical_effects board) (input_step_no i)
    (input_exit_wait i) (input_tick i) s
    (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      (input_step_no i) (input_exit_wait i) s
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) waiting trace
      (macro_boundary_outcome obs).
Proof.
  intros Hmachine Hexit Htick Hcase Hrun.
  destruct Hcase as
    (Hwait & Hnone & Hfp & raw & fetch_txns & tlb & ic & fmt & len & second &
     Hfetch & Hfetchbus & Hopcode & Hfmt & Hactive & Hplan).
  set (rs := bv_extract 15 5 raw).
  set (imm := bv_extract 20 12 raw).
  set (w := scalar_fp_access_width fmt).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccLoad).
  change (scalar_virtual_ranges true va w = [(va, len); second]) in Hplan.
  assert (Hmis : is_aligned va w = false).
  { destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned va w true Halign) in Hplan. discriminate. }
  assert (Hwidth : w = W4 \/ w = W8) by (destruct fmt; auto).
  destruct (scalar_paged_two_range_split va w len second Hplan) as (Hlen & _ & Hsecond).
  assert (Hhigh_word : snd second = 4%nat -> fmt = Fp64 /\ len = 4%nat).
  { intro Hfour. rewrite Hsecond in Hfour.
    change ((width_bytes w - len)%nat = 4%nat) in Hfour.
    change (0 < Z.of_nat len < Z.of_nat (width_bytes w)) in Hlen.
    destruct fmt; cbn [w scalar_fp_access_width width_bytes] in Hfour, Hlen;
      [lia | split; [reflexivity | lia]]. }
  destruct (scalar_exact_board_translated_first_fp_load_route_total
    cs priv tlb va w len second (sys_ram sys) Hplan)
    as (walk_low & result_low & Hwalk_low & Hbus_low & Hroute_low).
  destruct result_low as [pa_low tlb_low | exc_low].
  2: {
    eapply scalar_exact_board_source_raw_fp_load_first_translation_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    unfold scalar_exact_board_source_raw_fp_load_first_translation_case.
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists raw, fetch_txns, tlb, ic, fmt, walk_low, exc_low.
    exact (conj Hfetch (conj Hfetchbus (conj Hopcode (conj Hfmt (conj Hwalk_low Hbus_low))))). }
  destruct (scalar_exact_board_first_w8_load_ok_cases cs eff len pa_low tlb_low Hroute_low)
    as [Hfault_low | [[rom_low Hmemory_low] | Hclint_low]].
  - eapply scalar_exact_board_source_raw_fp_translated_first_load_fault_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    unfold scalar_exact_board_source_raw_fp_translated_first_load_fault_case.
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists raw, fetch_txns, tlb, ic, fmt, pa_low, tlb_low, walk_low, len, second.
    exact (conj Hfetch (conj Hfetchbus (conj Hopcode (conj Hfmt
      (conj Hmis (conj Hplan (conj Hactive (conj Hwalk_low (conj Hfault_low Hbus_low))))))))).
  - destruct (scalar_exact_board_translated_high_fp_load_route_total
      cs priv tlb_low va w len second (sys_ram sys) Hwidth Hplan)
      as (walk_high & result_high & Hwalk_high & Hbus_high & Hroute_high).
    destruct result_high as [pa_high tlb_high | exc_high].
    + destruct (scalar_exact_board_high_w8_load_ok_cases cs eff (snd second) pa_high tlb_high Hroute_high)
        as [Hfault_high | [(rom_high & Hmemory_high & _) | [Hclint_high | Hsig_high]]].
      * assert (Hfault :
          scalar_exact_board_source_raw_fp_translated_memory_low_high_load_access_fault_case sys h).
        { unfold scalar_exact_board_high_w8_load_access_failure in Hfault_high.
          destruct Hfault_high as [Hpma | [[rom_high [fault Hdenied]] | [Hclint | Hsig]]].
          all: unfold scalar_exact_board_source_raw_fp_translated_memory_low_high_load_access_fault_case.
          all: split; [exact Hwait|]; split; [exact Hnone|]; split; [exact Hfp|].
          all: exists raw, fetch_txns, tlb, ic, fmt, rom_low, pa_low, pa_high, len, second,
            walk_low, walk_high, tlb_low, tlb_high.
          all: first [exists (scalar_fault_address (fst second) pa_high fault) | exists (fst second)].
          all: split; [exact Hfetch|]; split; [exact Hfetchbus|]; split; [exact Hopcode|]; split; [exact Hfmt|].
          all: split; [exact Hmis|]; split; [exact Hactive|]; split; [exact Hplan|];
            split; [exact Hwalk_low|]; split; [exact Hmemory_low|]; split; [exact Hwalk_high|];
            split; [|exact (conj Hbus_low Hbus_high)].
          - left. exact (conj eq_refl Hpma).
          - right. left. exists rom_high, fault. exact (conj eq_refl Hdenied).
          - right. right. left. exact (conj eq_refl Hclint).
          - right. right. right. exact (conj eq_refl Hsig). }
        eapply scalar_exact_board_source_raw_fp_translated_memory_low_high_load_access_fault_step;
          eassumption.
      * eapply scalar_exact_board_source_raw_fp_served_load_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_raw_fp_served_load_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists raw, fetch_txns, tlb, ic, fmt.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|]. split; [exact Hfmt|].
        do 6 right. exists rom_low, rom_high, len, second, pa_low, tlb_low, pa_high, tlb_high, walk_low, walk_high.
        exact (conj Hactive (conj Hplan (conj Hwalk_low (conj Hmemory_low
          (conj Hwalk_high (conj Hmemory_high (conj Hbus_low Hbus_high))))))).
      * destruct Hclint_high as (Hfour & Hwindow & Haccept & Hpmp).
        destruct (Hhigh_word Hfour) as (Hfmt64 & Hlen4).
        eapply scalar_exact_board_source_raw_fp_memory_low_clint_high_load_success_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_raw_fp_memory_low_clint_high_load_success_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists raw, fetch_txns, tlb, ic, fmt.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|]. split; [exact Hfmt|].
        exists rom_low, second, pa_low, pa_high, tlb_low, tlb_high, walk_low, walk_high.
        subst fmt len.
        pose proof (memory_first_word_pmp cs priv tlb va second walk_low pa_low tlb_low
          rom_low Hplan Hwalk_low Hmemory_low) as Hallow_low.
        split; [exact eq_refl|].
        split; [exact Hactive|].
        split; [exact Hmis|].
        split; [exact Hplan|].
        split; [exact Hwalk_low|].
        split; [exact Hmemory_low|].
        split; [exact Hallow_low|].
        split; [exact Hwalk_high|].
        split; [exact Hwindow|].
        split; [exact Haccept|].
        split; [exact Hpmp|].
        exact (conj Hbus_low Hbus_high).
      * destruct Hsig_high as (-> & Hfour & Hpmp).
        destruct (Hhigh_word Hfour) as (Hfmt64 & Hlen4).
        eapply scalar_exact_board_source_raw_fp_memory_low_sig_high_load_success_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_raw_fp_memory_low_sig_high_load_success_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists raw, fetch_txns, tlb, ic, fmt.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|]. split; [exact Hfmt|].
        exists rom_low, second, pa_low, tlb_low, tlb_high, walk_low, walk_high.
        subst fmt len.
        split; [exact eq_refl|].
        split; [exact Hactive|].
        split; [exact Hmis|].
        split; [exact Hplan|].
        split; [exact Hwalk_low|].
        split; [exact Hmemory_low|].
        split; [exact Hwalk_high|].
        split; [exact Hpmp|].
        exact (conj Hbus_low Hbus_high).
    + eapply scalar_exact_board_source_raw_fp_translated_memory_low_high_load_translation_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_source_raw_fp_translated_memory_low_high_load_translation_fault_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists raw, fetch_txns, tlb, ic, fmt, rom_low, pa_low, len, second,
        walk_low, walk_high, tlb_low, exc_high.
      repeat first [assumption | split].
  - destruct Hclint_low as (Hlen4 & Huniform & Hwindow & Haccept & Hallow).
    subst len.
    assert (Hfmt64 : fmt = Fp64).
    { change (0 < Z.of_nat 4 < Z.of_nat (width_bytes w)) in Hlen.
      destruct fmt; cbn [w scalar_fp_access_width width_bytes] in Hlen; [lia | reflexivity]. }
    subst fmt.
    change (scalar_virtual_ranges true va W8 = [(va, 4%nat); second]) in Hplan.
    assert (Hfour : snd second = 4%nat) by now rewrite Hsecond.
    destruct (scalar_exact_board_translated_high_fp_load_route_total
      cs priv tlb_low va W8 4%nat second (sys_ram sys) (or_intror eq_refl) Hplan)
      as (walk_high & result_high & Hwalk_high & Hbus_high & Hroute_high).
    destruct result_high as [pa_high tlb_high | exc_high].
    + destruct (scalar_exact_board_high_w8_load_ok_cases cs eff (snd second) pa_high tlb_high Hroute_high)
        as [Hfault_high | [(rom_high & Hmemory_high & Hrom_addr) | [Hclint_high | Hsig_high]]].
      * pose proof (scalar_exact_board_high_w8_word_access_fault_route
          cs priv tlb_low va second walk_high pa_high tlb_high Hplan Hwalk_high Hfault_high) as Hfault.
        eapply scalar_exact_board_source_raw_fp_translated_clint_low_high_load_access_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_raw_fp_translated_clint_low_high_load_access_fault_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists raw, fetch_txns, tlb, ic, pa_low, pa_high, second, walk_low, walk_high, tlb_low, tlb_high.
        repeat first [assumption | split].
      * rewrite Hfour in Hmemory_high.
        destruct rom_high.
        -- specialize (Hrom_addr eq_refl). subst pa_high.
           destruct Hmemory_high as (Hchecks & _).
           pose proof (scalar_paged_second_range_translated_word_width cfg cs tlb_low priv
             va 4%nat second walk_high scalar_boot_rom_load_pa tlb_high Hplan Hwalk_high) as Hword.
           assert (Hpmp : pmp_check (csr_pmp cs) eff scalar_boot_rom_load_pa W4 AccLoad = true).
           { unfold scalar_physical_checks in Hchecks.
             assert (Hnatural : scalar_aligned_odd_range scalar_boot_rom_load_pa 4 = false) by reflexivity.
             rewrite Hnatural, Hword in Hchecks.
             change (scalar_first_denied
               [(bv_add_Z scalar_boot_rom_load_pa 0, W4,
                 pmp_check (csr_pmp cs) eff (bv_add_Z scalar_boot_rom_load_pa 0) W4 AccLoad)] = None) in Hchecks.
             rewrite bv_add_Z_0 in Hchecks.
             destruct (pmp_check (csr_pmp cs) eff scalar_boot_rom_load_pa W4 AccLoad);
               [reflexivity | discriminate]. }
           eapply scalar_exact_board_source_raw_fp_clint_low_rom_high_load_success_step;
             [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
           unfold scalar_exact_board_source_raw_fp_clint_low_rom_high_load_success_case.
           split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
           exists raw, fetch_txns, tlb, ic, Fp64.
           split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|]. split; [exact Hfmt|].
           exists second, pa_low, tlb_low, tlb_high, walk_low, walk_high.
           split; [exact eq_refl|].
           split; [exact Hactive|].
           split; [exact Hmis|].
           split; [exact Hplan|].
           split; [exact Hwalk_low|].
           split; [exact Huniform|].
           split; [exact Hwindow|].
           split; [exact Haccept|].
           split; [exact Hallow|].
           split; [exact Hwalk_high|].
           split; [exact Hpmp|].
           split; [exact Hbus_low|].
           exact Hbus_high.
        -- destruct Hmemory_high as (Hchecks & Hrange).
           eapply scalar_exact_board_source_raw_fp_clint_ram_load_success_step;
             [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
           unfold scalar_exact_board_source_raw_fp_clint_ram_load_success_case.
           split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
           exists raw, fetch_txns, tlb, ic, Fp64.
           split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|]. split; [exact Hfmt|].
           do 7 right. exists second, pa_low, tlb_low, pa_high, tlb_high, walk_low, walk_high.
           split; [exact eq_refl|].
           split; [exact Hactive|].
           split; [exact Hmis|].
           split; [exact Hplan|].
           split; [exact Hwalk_low|].
           split; [exact Huniform|].
           split; [exact Hwindow|].
           split; [exact Haccept|].
           split; [exact Hallow|].
           split; [exact Hwalk_high|].
           split; [exact Hchecks|].
           split; [exact Hrange|].
           split; [exact Hbus_low|].
           exact Hbus_high.
      * destruct Hclint_high as (_ & Hwindow_high & Haccept_high & Hallow_high).
        eapply scalar_exact_board_source_raw_fp_clint_clint_load_success_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_raw_fp_clint_clint_load_success_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists raw, fetch_txns, tlb, ic, Fp64.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|]. split; [exact Hfmt|].
        do 7 right. exists second, pa_low, tlb_low, pa_high, tlb_high, walk_low, walk_high.
        split; [exact eq_refl|].
        split; [exact Hactive|].
        split; [exact Hmis|].
        split; [exact Hplan|].
        split; [exact Hwalk_low|].
        split; [exact Huniform|].
        split; [exact Hwindow|].
        split; [exact Haccept|].
        split; [exact Hallow|].
        split; [exact Hwalk_high|].
        split; [exact Hwindow_high|].
        split; [exact Haccept_high|].
        split; [exact Hallow_high|].
        split; [exact Hbus_low|].
        exact Hbus_high.
      * destruct Hsig_high as (-> & _ & Hallow_high).
        eapply scalar_exact_board_source_raw_fp_clint_sig_load_success_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_raw_fp_clint_sig_load_success_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists raw, fetch_txns, tlb, ic, Fp64.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|]. split; [exact Hfmt|].
        do 7 right. exists second, pa_low, tlb_low, tlb_high, walk_low, walk_high.
        split; [exact eq_refl|].
        split; [exact Hactive|].
        split; [exact Hmis|].
        split; [exact Hplan|].
        split; [exact Hwalk_low|].
        split; [exact Huniform|].
        split; [exact Hwindow|].
        split; [exact Haccept|].
        split; [exact Hallow|].
        split; [exact Hwalk_high|].
        split; [exact Hallow_high|].
        split; [exact Hbus_low|].
        exact Hbus_high.
    + eapply scalar_exact_board_source_raw_fp_translated_clint_low_high_load_translation_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_source_raw_fp_translated_clint_low_high_load_translation_fault_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists raw, fetch_txns, tlb, ic, pa_low, second, walk_low, walk_high, tlb_low, exc_high.
      repeat first [assumption | split].
Qed.

Theorem scalar_exact_board_source_raw_fp_split_load_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_split_load_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_fp_split_load_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
