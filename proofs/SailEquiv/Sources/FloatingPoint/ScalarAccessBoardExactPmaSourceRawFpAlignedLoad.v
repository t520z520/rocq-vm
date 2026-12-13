(** * Source-driven dispatch for aligned FLW and FLD *)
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
  SailRun SailBridge BoardMmioTrace ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaMmioTraceReplay MacroSchedule ScalarAccessFpLoadExecution
  ScalarAccessBoardExactPmaSourceRawFpLoadFirstTranslationTrap
  ScalarAccessBoardExactPmaSourceRawFpServedLoadSchedule
  ScalarAccessBoardExactPmaSourceRawFpBareAlignedPhysicalLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpBareAlignedDeviceLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedAlignedPmaLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedAlignedPmpLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedAlignedClintLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpTranslatedAlignedSigLoadDeviceFaultSchedule
  ScalarAccessBoardExactPmaAlignedLoadPmaCases
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedLoadDeviceVirtual
  ScalarAccessBoardExactPmaClintTranslatedAlignedLoadDeviceVirtual
  ScalarAccessTranslatedAlignment ScalarAccessSourceTranslationTotal
  ScalarAccessAlignedVirtualLoad
  ScalarAccessBoardExactPmaDataWalkRouteTotal
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultSource
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedSigPlatformLoadSource
  ScalarAccessBoardExactPmaBareSigWordLoadBody
  ScalarAccessRawFpMemoryEncoding ICacheBoundary.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Local Lemma scalar_exact_board_raw_fp_aligned_sig_load_cases fmt pa :
  scalar_sig_load_register_rejected pa (scalar_fp_access_width fmt) \/
  exists platform, fmt = Fp32 /\ pa = scalar_bare_sig_word_pa platform.
Proof.
  destruct fmt; [|left; discriminate].
  destruct (decide (pa = scalar_sig_version_load_pa)) as [Hversion | Hversion].
  - right. exists false. exact (conj eq_refl Hversion).
  - destruct (decide (pa = scalar_sig_platform_load_pa)) as [Hplatform | Hplatform].
    + right. exists true. exact (conj eq_refl Hplatform).
    + left. intros _. exact (conj Hversion Hplatform).
Qed.

Definition scalar_exact_board_source_raw_fp_aligned_load_case sys h : Prop :=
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
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    is_aligned va (scalar_fp_access_width fmt) = true.

Definition scalar_exact_board_source_raw_fp_aligned_load_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) ->
    scalar_exact_board_source_raw_fp_aligned_load_case sys h.

Theorem scalar_exact_board_source_raw_fp_aligned_load_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_raw_fp_aligned_load_case sys h ->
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
    (Hwait & Hnone & Hfp & raw & fetch_txns & tlb & ic & fmt &
     Hfetch & Hfetchbus & Hopcode & Hfmt & Halign).
  set (rs := bv_extract 15 5 raw).
  set (imm := bv_extract 20 12 raw).
  set (w := scalar_fp_access_width fmt).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccLoad).
  change (is_aligned va w = true) in Halign.
  destruct (translation_active cs eff) eqn:Hactive.
  - pose proof (scalar_exact_boundary_single_hart _ _ _ _
      (proj2 (proj2 (proj1 Hmachine)))) as Hsingle.
    destruct (scalar_exact_board_data_walk_route_total cs priv tlb va AccLoad sys Hsingle)
      as (walk & result & Hwalk & Hbus & Hsafe & _ & Hmmio).
    destruct result as [pa final_tlb | exc].
    2: {
      eapply scalar_exact_board_source_raw_fp_load_first_translation_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_source_raw_fp_load_first_translation_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists raw, fetch_txns, tlb, ic, fmt, walk, exc.
      split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|]. split; [exact Hfmt|].
      exact (conj Hwalk Hbus).
    }
    pose proof (translate_addr_direct_success_preserves_alignment _ _ _ _ _ _ _ _ _ _
      Hwalk Halign) as Hpa_align.
    destruct (scalar_exact_board_aligned_load_cases cs eff pa w Hpa_align)
      as [Hpma | [[attrs [Hpma Hpmp]] | (Hpmp & [Hsig | [Hclint | [from_rom Hmemory]]])]].
    + eapply scalar_exact_board_source_raw_fp_translated_aligned_pma_load_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_source_raw_fp_translated_aligned_pma_load_fault_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists raw, fetch_txns, tlb, ic, fmt, pa, final_tlb, walk.
      split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|]. split; [exact Hfmt|].
      split; [exact Halign|]. split; [exact Hactive|].
      exact (conj Hwalk (conj Hbus (conj Hpma (conj Hsafe Hmmio)))).
    + eapply scalar_exact_board_source_raw_fp_translated_aligned_pmp_load_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_source_raw_fp_translated_aligned_pmp_load_fault_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists raw, fetch_txns, tlb, ic, fmt, pa, final_tlb, walk.
      split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|]. split; [exact Hfmt|].
      split; [exact Halign|]. split; [exact Hactive|].
      split; [exact Hwalk|]. split; [exact Hbus|].
      exact (ex_intro _ attrs (conj Hpma Hpmp)).
    + destruct (scalar_exact_board_raw_fp_aligned_sig_load_cases fmt pa)
        as [Hreject | (platform & Hfmt32 & Hpa)].
      * assert (Hsigcase :
          scalar_exact_board_source_raw_fp_translated_aligned_sig_load_device_fault_case sys h).
        {
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists raw, fetch_txns, tlb, ic, fmt, pa, final_tlb, walk.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|].
        split; [exact Hfmt|]. split; [exact Halign|]. split; [exact Hactive|].
        exact (conj Hwalk (conj Hsig (conj Hreject (conj Hpmp Hbus)))).
        }
        pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
          i s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
          waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
        set (fixed := {| input_irqs := input_irqs i; input_mtime := input_mtime i;
          input_step_no := input_step_no i; input_exit_wait := false;
          input_tick := fun _ => true |}).
        (* Project the constructed MMIO round through the one-step schedule. *)
        destruct (scalar_exact_board_source_raw_fp_translated_aligned_sig_load_device_fault_step
          initial_ram disk sectors fixed sys h s waiting final final_mem trace
          Hmachine eq_refl eq_refl Hsigcase Hfixed)
          as (sys' & h' & obs & Hmem & Hboundary & Hround).
        assert (Hone : @scalar_exact_board_mmio_trace_schedule SailFloatOps initial_ram disk sectors
          sys h s [fixed] [(waiting, final, mkSailPhysicalMemory (sys_rom sys') (sys_ram sys'), trace)]
          [(obs, board_mmio_trace board (macro_bus_trace obs))] sys' h').
        { econstructor; [|exact Hround | constructor]. rewrite Hmem in Hfixed. exact Hfixed. }
        pose proof (@scalar_exact_board_mmio_trace_schedule_projects_source SailFloatOps
          initial_ram disk sectors _ _ _ _ _ _ _ _ Hone) as Hsource.
        pose proof (@scalar_exact_board_mmio_trace_schedule_projects_outcomes SailFloatOps
          initial_ram disk sectors _ _ _ _ _ _ _ _ Hone) as Houtcome.
        exists sys', h', obs. split; [exact Hmem|]. split; [exact Hboundary|]. split.
        { inversion Hsource as [|sys0 h0 observation sys1 h1 tail sysf hf Hstep Htail]; subst.
          inversion Htail; subst. exact Hstep. }
        rewrite Hexit. inversion Houtcome; subst. assumption.
      * eapply scalar_exact_board_source_raw_fp_served_load_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_raw_fp_served_load_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists raw, fetch_txns, tlb, ic, fmt.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|].
        split; [exact Hfmt|]. do 3 right. left. exists platform, walk, final_tlb.
        subst fmt pa. exact (conj eq_refl (conj Halign (conj Hactive
          (conj Hwalk (conj Hpmp Hbus))))).
    + assert (Hnative : scalar_clint_native_register_rejected pa w \/
          ~ scalar_clint_native_register_rejected pa w).
      { unfold scalar_clint_native_register_rejected.
         destruct (sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w);
           [right; discriminate|now left]. }
      destruct Hnative as [Hreject | Haccept].
      * eapply scalar_exact_board_source_raw_fp_translated_aligned_clint_load_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_raw_fp_translated_aligned_clint_load_fault_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists raw, fetch_txns, tlb, ic, fmt, pa, final_tlb, walk.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|]. split; [exact Hfmt|].
        split; [exact Halign|]. split; [exact Hactive|]. split; [exact Hwalk|].
        split; [exact Hclint|]. split; [|exact Hbus].
        unfold scalar_clint_translated_aligned_load_fault_cause. right. exact (conj Hpmp Hreject).
      * eapply scalar_exact_board_source_raw_fp_served_load_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_raw_fp_served_load_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists raw, fetch_txns, tlb, ic, fmt.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|]. split; [exact Hfmt|].
        right; left. exists pa, walk, final_tlb.
        split; [exact Hactive|]. split; [exact Halign|]. split; [exact Hwalk|].
        exact (conj Hclint (conj Haccept (conj Hpmp Hbus))).
    + eapply scalar_exact_board_source_raw_fp_served_load_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_source_raw_fp_served_load_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists raw, fetch_txns, tlb, ic, fmt.
      split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|]. split; [exact Hfmt|].
      do 5 right. left. exists from_rom, pa, walk, final_tlb.
      split; [exact Hactive|].
      split; [exact (scalar_virtual_ranges_aligned va w true Halign)|].
      exact (conj Hwalk (conj Hmemory Hbus)).
  - destruct (scalar_exact_board_aligned_load_cases cs eff va w Halign)
      as [Hpma | [[attrs [Hpma Hpmp]] | (Hpmp & [Hsig | [Hclint | [from_rom Hmemory]]])]].
    + eapply scalar_exact_board_source_raw_fp_bare_aligned_physical_load_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_source_raw_fp_bare_aligned_physical_load_fault_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists raw, fetch_txns, tlb, ic, fmt.
      split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|]. split; [exact Hfmt|].
      split; [exact Hactive|]. split; [exact Halign|]. right. exact Hpma.
    + eapply scalar_exact_board_source_raw_fp_bare_aligned_physical_load_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_source_raw_fp_bare_aligned_physical_load_fault_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists raw, fetch_txns, tlb, ic, fmt.
      split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|]. split; [exact Hfmt|].
      split; [exact Hactive|]. split; [exact Halign|]. left. exact Hpmp.
    + destruct (scalar_exact_board_raw_fp_aligned_sig_load_cases fmt va)
        as [Hreject | (platform & Hfmt32 & Hva)].
      * eapply scalar_exact_board_source_raw_fp_bare_aligned_device_load_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_raw_fp_bare_aligned_device_load_fault_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists raw, fetch_txns, tlb, ic, fmt.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|].
        split; [exact Hfmt|]. split; [exact Hactive|]. split; [exact Hpmp|].
        right. exact (conj Halign (conj Hsig Hreject)).
      * eapply scalar_exact_board_source_raw_fp_served_load_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_raw_fp_served_load_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists raw, fetch_txns, tlb, ic, fmt.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|].
        split; [exact Hfmt|]. do 2 right. left. exists platform.
        subst fmt. exact (conj eq_refl (conj Hva (conj Hactive Hpmp))).
    + assert (Hnative : scalar_clint_native_register_rejected va w \/
          ~ scalar_clint_native_register_rejected va w).
      { unfold scalar_clint_native_register_rejected.
         destruct (sail_clint_register_width 0xC0000 (bv_unsigned va - 0x02000000) w);
           [right; discriminate|now left]. }
      destruct Hnative as [Hreject | Haccept].
      * eapply scalar_exact_board_source_raw_fp_bare_aligned_device_load_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_raw_fp_bare_aligned_device_load_fault_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists raw, fetch_txns, tlb, ic, fmt.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|]. split; [exact Hfmt|].
        split; [exact Hactive|]. split; [exact Hpmp|].
        left. unfold scalar_clint_aligned_wide_load_device_scope.
        split; [destruct fmt; cbn [w scalar_fp_access_width]; auto|].
        split; [exact Hclint|].
        split; [|exact Hreject].
        unfold is_aligned in Halign. apply bool_decide_eq_true in Halign.
        rewrite Z.rem_mod_nonneg; [exact Halign | apply bv_unsigned_in_range | destruct fmt; reflexivity].
      * eapply scalar_exact_board_source_raw_fp_served_load_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_raw_fp_served_load_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists raw, fetch_txns, tlb, ic, fmt.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|]. split; [exact Hfmt|].
        left. split; [exact Hactive|]. split; [exact Halign|].
        exact (conj Hclint (conj Haccept Hpmp)).
    + eapply scalar_exact_board_source_raw_fp_served_load_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_source_raw_fp_served_load_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists raw, fetch_txns, tlb, ic, fmt.
      split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|]. split; [exact Hfmt|].
      do 4 right. left. exists from_rom. exact (conj Hactive Hmemory).
Qed.

Theorem scalar_exact_board_source_raw_fp_aligned_load_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_aligned_load_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_fp_aligned_load_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
