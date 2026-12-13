(** * Source-driven dispatch for a misaligned RVC FLD *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaBoundary
  SailPhysicalBus SailScalarPhysicalBus SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailRun SailBridge MacroSchedule ScalarAccessFpLoadExecution
  ScalarAccessBoardExactPmaSourceRvcFpFirstTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpSplitLoadAccessFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpLowRamHighTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpLowClintHighTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpServedLoadSchedule
  ScalarAccessBoardExactPmaTranslatedFirstW8LoadRoute
  ScalarAccessBoardExactPmaTranslatedHighW8LoadRoute
  ScalarAccessBoardExactPmaTranslatedW8LoadRouteCases
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedBootRomLoadSource
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaFpSplitLoadBody
  ScalarAccessAlignedVirtualLoad
  ICacheBoundary.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_rvc_fp_split_load_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists half fetch_txns tlb ic rs rd (imm : bv 12) len second,
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    decode16 half = Some (I_FLoad Fp64 rd rs (sext64 imm)) /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccLoad) = true /\
    scalar_virtual_ranges true va W8 = [(va, len); second].

Definition scalar_exact_board_source_rvc_fp_split_load_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) ->
    scalar_exact_board_source_rvc_fp_split_load_case sys h.

Theorem scalar_exact_board_source_rvc_fp_split_load_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_rvc_fp_split_load_case sys h ->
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
    (Hwait & Hnone & Hfp & half & fetch_txns & tlb & ic & rs & rd & imm &
     len & second & Hfetch & Hfetchbus & Hdecode & Hactive & Hplan).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccLoad).
  change (scalar_virtual_ranges true va W8 = [(va, len); second]) in Hplan.
  assert (Hmis : is_aligned va W8 = false).
  { destruct (is_aligned va W8) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned _ W8 true Halign) in Hplan. discriminate. }
  destruct (scalar_paged_two_range_split va W8 len second Hplan)
    as (Hlen & Hsplit & Hsecond).
  change (0 < Z.of_nat len < 8) in Hlen.
  assert (Hcomplement : snd second = (8 - len)%nat).
  { now rewrite Hsecond. }
  destruct (scalar_exact_board_translated_first_w8_load_route_total
    cs priv tlb va len second (sys_ram sys) Hplan)
    as (walk_low & result_low & Hwalk_low & Hbus_low & Hroute_low).
  destruct result_low as [pa_low tlb_low | exc_low].
  2: {
    eapply scalar_exact_board_source_rvc_fp_first_translation_fault_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    unfold scalar_exact_board_source_rvc_fp_first_translation_fault_case.
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists half, fetch_txns, tlb, ic, rs, rd, imm, exc_low, walk_low.
    split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|].
    split; [|exact (conj Hwalk_low Hbus_low)].
    right. split; [exact Hactive|].
    exists (Z.of_nat len). exact (conj Hlen Hsplit).
  }
  destruct (scalar_exact_board_first_w8_load_ok_cases _ _ _ _ _ Hroute_low)
    as [Hfault_low | [[rom_low Hmemory_low] | Hclint_low]].
  - eapply scalar_exact_board_source_rvc_fp_split_load_access_fault_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    unfold scalar_exact_board_source_rvc_fp_split_load_access_fault_case.
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists half, fetch_txns, tlb, ic, rs, rd, imm, len, second.
    split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|].
    split; [exact Hactive|]. split; [exact Hplan|].
    left. exists pa_low, walk_low, tlb_low. exact (conj Hwalk_low (conj Hbus_low Hfault_low)).
  - destruct (scalar_exact_board_translated_high_w8_load_route_total
      cs priv tlb_low va len second (sys_ram sys) Hplan)
      as (walk_high & result_high & Hwalk_high & Hbus_high & Hroute_high).
    destruct result_high as [pa_high tlb_high | exc_high].
    + destruct (scalar_exact_board_high_w8_load_ok_cases cs eff (snd second) pa_high tlb_high Hroute_high)
        as [Hfault_high | [(rom_high & Hmemory_high & Hrom_base) |
          [Hclint_high | Hsig_high]]].
      * eapply scalar_exact_board_source_rvc_fp_split_load_access_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_rvc_fp_split_load_access_fault_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists half, fetch_txns, tlb, ic, rs, rd, imm, len, second.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|].
        split; [exact Hactive|]. split; [exact Hplan|].
        right. left. exists rom_low, pa_low, pa_high, tlb_low, tlb_high, walk_low, walk_high.
        repeat (first [assumption | progress split]).
      * eapply scalar_exact_board_source_rvc_fp_served_load_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_rvc_fp_served_load_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists half, fetch_txns, tlb, ic, rs, rd, imm.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|].
        do 7 right.
        exists rom_low, rom_high, len, second, pa_low, tlb_low, pa_high, tlb_high, walk_low, walk_high.
        repeat (first [assumption | progress split]).
      * destruct Hclint_high as (Hfour & Hwindow & Haccept & Hpmp).
        assert (Hlen4 : len = 4%nat).
        { change (snd second = 4%nat) in Hfour. rewrite Hcomplement in Hfour. lia. }
        subst len.
        eapply scalar_exact_board_source_rvc_fp_served_load_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_rvc_fp_served_load_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists half, fetch_txns, tlb, ic, rs, rd, imm.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|].
        do 3 right. left.
        exists rom_low, second, pa_low, tlb_low, pa_high, tlb_high, walk_low, walk_high.
        repeat (first [assumption | progress split]).
      * destruct Hsig_high as (Haddress & Hfour & Hpmp).
        assert (Hlen4 : len = 4%nat).
        { change (snd second = 4%nat) in Hfour. rewrite Hcomplement in Hfour. lia. }
        subst len.
        eapply scalar_exact_board_source_rvc_fp_served_load_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_rvc_fp_served_load_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists half, fetch_txns, tlb, ic, rs, rd, imm.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|].
        do 2 right. left.
        exists rom_low, second, pa_low, tlb_low, pa_high, tlb_high, walk_low, walk_high.
        repeat (first [assumption | progress split | progress subst pa_high | reflexivity]).
    + eapply scalar_exact_board_source_rvc_fp_low_ram_high_translation_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_source_rvc_fp_low_ram_high_translation_fault_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists half, fetch_txns, tlb, ic, rs, rd, imm, len, second,
        rom_low, pa_low, tlb_low, exc_high, walk_low, walk_high.
      split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|].
      split; [exact Hmis|]. split; [exact Hactive|]. split; [exact Hplan|].
      split; [exact Hwalk_low|]. split; [exact Hmemory_low|]. split; [exact Hwalk_high|].
      exact (conj Hbus_low Hbus_high).
  - destruct Hclint_low as (Hfour_low & Hwidth_low & Hwindow_low & Haccept_low & Hpmp_low).
    subst len.
    assert (Hfour_high : snd second = 4%nat) by exact Hcomplement.
    destruct (scalar_exact_board_translated_high_w8_load_route_total
      cs priv tlb_low va 4 second (sys_ram sys) Hplan)
      as (walk_high & result_high & Hwalk_high & Hbus_high & Hroute_high).
    destruct result_high as [pa_high tlb_high | exc_high].
    + destruct (scalar_exact_board_high_w8_load_ok_cases cs eff (snd second) pa_high tlb_high Hroute_high)
        as [Hfault_high | [(rom_high & Hmemory_high & Hrom_base) |
          [Hclint_high | Hsig_high]]].
      * eapply scalar_exact_board_source_rvc_fp_split_load_access_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_rvc_fp_split_load_access_fault_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists half, fetch_txns, tlb, ic, rs, rd, imm, 4%nat, second.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|].
        split; [exact Hactive|]. split; [exact Hplan|].
        right. right. exists pa_low, pa_high, tlb_low, tlb_high, walk_low, walk_high.
        split; [reflexivity|]. split; [exact Hwalk_low|]. split; [exact Hwidth_low|].
        split; [exact Hwindow_low|]. split; [exact Haccept_low|]. split; [exact Hpmp_low|].
        split; [exact Hwalk_high|]. split; [exact Hfault_high|].
        exact (conj Hbus_low Hbus_high).
      * rewrite Hfour_high in Hmemory_high.
        eapply scalar_exact_board_source_rvc_fp_served_load_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_rvc_fp_served_load_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists half, fetch_txns, tlb, ic, rs, rd, imm.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|].
        do 4 right. left.
        exists second, pa_low, tlb_low, pa_high, tlb_high, walk_low, walk_high.
        split; [exact Hactive|]. split; [exact Hplan|].
        split; [exact Hwalk_low|]. split; [exact Hwidth_low|].
        split; [exact Hwindow_low|]. split; [exact Haccept_low|].
        split; [exact Hpmp_low|]. split; [exact Hwalk_high|].
        split; [|exact (conj Hbus_low Hbus_high)].
        left. right.
        destruct rom_high.
        -- left. specialize (Hrom_base eq_refl). split; [exact Hrom_base|].
           subst pa_high.
           destruct Hmemory_high as (Hchecks & _).
           unfold scalar_physical_checks in Hchecks.
           assert (Hnative : scalar_aligned_odd_range scalar_boot_rom_load_pa 4 = false)
             by reflexivity.
           assert (Hwidth : scalar_uniform_width scalar_boot_rom_load_pa 4 = W4)
             by reflexivity.
           rewrite Hnative, Hwidth in Hchecks.
           change (scalar_first_denied
             [(bv_add_Z scalar_boot_rom_load_pa 0, W4,
               pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad)
               (bv_add_Z scalar_boot_rom_load_pa 0) W4 AccLoad)] = None) in Hchecks.
           rewrite bv_add_Z_0 in Hchecks.
           change (pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad)
             scalar_boot_rom_load_pa W4 AccLoad = true).
           destruct (pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad)
             scalar_boot_rom_load_pa W4 AccLoad); [reflexivity|discriminate].
        -- right. exact Hmemory_high.
      * destruct Hclint_high as (_ & Hwindow_high & Haccept_high & Hpmp_high).
        eapply scalar_exact_board_source_rvc_fp_served_load_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_rvc_fp_served_load_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists half, fetch_txns, tlb, ic, rs, rd, imm.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|].
        do 4 right. left.
        exists second, pa_low, tlb_low, pa_high, tlb_high, walk_low, walk_high.
        split; [exact Hactive|]. split; [exact Hplan|].
        split; [exact Hwalk_low|]. split; [exact Hwidth_low|].
        split; [exact Hwindow_low|]. split; [exact Haccept_low|].
        split; [exact Hpmp_low|]. split; [exact Hwalk_high|].
        split; [|exact (conj Hbus_low Hbus_high)].
        right. exact (conj Hwindow_high (conj Haccept_high Hpmp_high)).
      * destruct Hsig_high as (Haddress & _ & Hpmp_high).
        eapply scalar_exact_board_source_rvc_fp_served_load_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_rvc_fp_served_load_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists half, fetch_txns, tlb, ic, rs, rd, imm.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|].
        do 4 right. left.
        exists second, pa_low, tlb_low, pa_high, tlb_high, walk_low, walk_high.
        split; [exact Hactive|]. split; [exact Hplan|].
        split; [exact Hwalk_low|]. split; [exact Hwidth_low|].
        split; [exact Hwindow_low|]. split; [exact Haccept_low|].
        split; [exact Hpmp_low|]. split; [exact Hwalk_high|].
        split; [|exact (conj Hbus_low Hbus_high)].
        left. left. exact (conj Haddress Hpmp_high).
    + eapply scalar_exact_board_source_rvc_fp_low_clint_high_translation_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_source_rvc_fp_low_clint_high_translation_fault_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists half, fetch_txns, tlb, ic, rs, rd, imm, second,
        pa_low, tlb_low, exc_high, walk_low, walk_high.
      split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|].
      split; [exact Hmis|]. split; [exact Hactive|]. split; [exact Hplan|].
      split; [exact Hwalk_low|]. split; [exact Hwidth_low|].
      split; [exact Hwindow_low|]. split; [exact Haccept_low|]. split; [exact Hpmp_low|].
      split; [exact Hwalk_high|]. exact (conj Hbus_low Hbus_high).
Qed.

Theorem scalar_exact_board_source_rvc_fp_split_load_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_rvc_fp_split_load_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_rvc_fp_split_load_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
