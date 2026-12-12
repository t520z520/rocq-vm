(** * Source-driven dispatch for singleton C.FSD and C.FSDSP *)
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
  SailRun SailBridge MacroSchedule ScalarAccessFpStoreExecution ICacheBoundary
  ScalarAccessFpLoadExecution ScalarAccessSourceBoardMacro
  ScalarAccessSourceTranslationTotal ScalarAccessSourceTranslationDeterminism ScalarAccessAlignedRange
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStore
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaWord64StorePmaCases ScalarAccessBoardExactPmaSigStoreDecode
  ScalarAccessBoardExactPmaSourceRvcFpSingletonTranslationStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpAlignedProtectionStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpSingletonMisalignedProtectionStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpAlignedClintStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpTranslatedMisalignedClintStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpAlignedSigStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpAlignedClintStoreSuccessSchedule
  ScalarAccessBoardExactPmaSourceRvcFpBareMisalignedClintStoreFaultSchedule
  ScalarAccessBoardExactPmaRvcFpSingleRamStoreSchedule
  ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaTranslatedSigMisalignedStoreGeometry
  ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaSourceRvcFpSigPlatformSplitStoreFault
  ScalarAccessBoardExactPmaSourceRvcFpStoreFaultWithoutDeviceWrite
  ScalarAccessBoardExactPmaTranslatedSigMisalignedNativeStoreFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedSigMisalignedStorePmpFaultFromWalk.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_rvc_fp_singleton_store_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists half fetch_txns tlb ic rs src (imm : bv 12),
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) /\
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccStore in
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    scalar_virtual_ranges (translation_active cs eff) va W8 = [(va, width_bytes W8)] /\
    (forall walk pa tlb_data,
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) ->
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa 8 = true ->
      scalar_first_denied (scalar_physical_checks cs eff AccStore pa 8 pma_ram_attrs) = None ->
      icache_byte_matches_ram (sys_ram sys) ic ->
      icache_byte_matches_ram (mem_write_bytes (sys_ram sys) pa
        (word_to_le_bytes W8 (read_freg h src))) ic).


Definition scalar_exact_board_source_rvc_fp_singleton_store_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) ->
    scalar_exact_board_source_rvc_fp_singleton_store_case sys h.

Theorem scalar_exact_board_source_rvc_fp_singleton_store_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_rvc_fp_singleton_store_case sys h ->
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
    (Hwait & Hnone & Hfp & half & fetch_txns & tlb & ic & rs & src & imm &
     Hfetch & Hfetchbus & Hdecode & Hplan & Hcoherent).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccStore).
  destruct (scalar_sail_board_direct_translation_total 0x80000000 0 cs tlb priv
    AccStore va (sys_ram sys) ltac:(split; [reflexivity | apply Z.le_refl]))
    as (walk & result & Hwalk & Hbus & _).
  destruct result as [pa final_tlb | exc].
  2: {
    eapply scalar_exact_board_source_rvc_fp_singleton_translation_store_fault_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    unfold scalar_exact_board_source_rvc_fp_singleton_translation_store_fault_case.
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists half, fetch_txns, tlb, ic, rs, src, imm.
    split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|].
    exists walk, exc. exact (conj Hplan (conj Hwalk Hbus)). }
  assert (Hbare_walk : translation_active cs eff = false ->
    walk = [] /\ pa = va /\ final_tlb = tlb).
  { intro Hactive. destruct (scalar_source_direct_translation_ram_deterministic
          (vb_ram_base board) (vb_ram_size board) (sys_ram sys) cfg cs tlb priv AccStore va
          walk (TransOk pa final_tlb) [] (TransOk va tlb)
          Hwalk (TransDirect_Bare cfg cs tlb priv AccStore va Hactive) Hbus ltac:(constructor))
          as [Hevents Hresult].
    inversion Hresult; now repeat split. }
  assert (Halign_protect : is_aligned va W8 = true ->
    (pma_check_range cfg pa 8 AccStore false false = None \/
     pmp_check (csr_pmp cs) eff pa W8 AccStore = false) ->
    scalar_exact_board_source_rvc_fp_aligned_protection_store_fault_case sys h).
  { intros Halign Hdenied.
    unfold scalar_exact_board_source_rvc_fp_aligned_protection_store_fault_case.
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists half, fetch_txns, tlb, ic, rs, src, imm.
    split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|].
    split; [exact Halign|]. exists walk, final_tlb.
    destruct (translation_active cs eff) eqn:Hactive.
    - right. split; [exact Hactive|]. exists pa. exact (conj Hwalk (conj Hbus Hdenied)).
    - pose proof (Hbare_walk eq_refl) as Hbare.
      destruct Hbare as (-> & -> & ->).
      left. split; [exact Hactive|]. split; [reflexivity|]. split; [reflexivity|].
      destruct Hdenied as [Hpma | Hpmp]; [now right | now left]. }
  assert (Hmisalign_protect : is_aligned va W8 = false ->
    (pma_check_range cfg pa 8 AccStore false false = None \/
     sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa 8 = true /\
     exists fault, scalar_first_denied
       (scalar_physical_checks cs eff AccStore pa 8 pma_ram_attrs) = Some fault) ->
    scalar_exact_board_source_rvc_fp_singleton_misaligned_protection_store_fault_case sys h).
  { intros Halign Hdenied.
    unfold scalar_exact_board_source_rvc_fp_singleton_misaligned_protection_store_fault_case.
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists half, fetch_txns, tlb, ic, rs, src, imm.
    split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|].
    split; [exact Halign|]. split; [exact Hplan|].
    exists pa, walk, final_tlb. exact (conj Hwalk (conj Hbus Hdenied)). }
  destruct (scalar_exact_board_word64_store_pma_cases pa)
    as [Hpma | [[Hpma Hsig] | [[Hpma Hclint] | [Hpma Hram]]]].
  - destruct (is_aligned va W8) eqn:Halign.
    + eapply scalar_exact_board_source_rvc_fp_aligned_protection_store_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | exact (Halign_protect eq_refl (or_introl Hpma)) | exact Hrun].
    + eapply scalar_exact_board_source_rvc_fp_singleton_misaligned_protection_store_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | exact (Hmisalign_protect eq_refl (or_introl Hpma)) | exact Hrun].
  - destruct (is_aligned va W8) eqn:Halign.
    + destruct (pmp_check (csr_pmp cs) eff pa W8 AccStore) eqn:Hallow.
      * eapply scalar_exact_board_source_rvc_fp_aligned_sig_fsd_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_rvc_fp_aligned_sig_fsd_fault_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists half, fetch_txns, tlb, ic, rs, src, imm, pa, walk, final_tlb.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|].
        split; [exact Halign|]. split.
        { destruct (translation_active cs eff) eqn:Hactive.
          - right. exact (conj Hactive (conj Hwalk Hbus)).
          - left. destruct (Hbare_walk eq_refl) as (Hwalk_nil & Hpa & Htlb).
            exact (conj Hactive (conj Hpa (conj Hwalk_nil Htlb))). }
        split; [unfold range_contains; apply bool_decide_true; exact Hsig|].
        exact (conj Hallow eq_refl).
      * eapply scalar_exact_board_source_rvc_fp_aligned_protection_store_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | exact (Halign_protect eq_refl (or_intror eq_refl)) | exact Hrun].
    + assert (Hrange : range_contains sail_sig_base sail_sig_size pa W8 = true).
      { unfold range_contains. apply bool_decide_true. exact Hsig. }
      assert (Hpalign : is_aligned pa W8 = false).
      { rewrite (scalar_exact_board_translated_alignment_eq cs priv AccStore tlb
          va walk pa final_tlb W8 Hwalk). exact Halign. }
      pose proof Hmachine as [(Hreach & _ & Hboundary) _].
      destruct (scalar_exact_board_reachable_data_profile
        initial_ram disk sectors sys h s Hreach Hboundary)
        as (Hpaging & Hsatp & _ & Hpmp & _).
      pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
      destruct (scalar_first_denied (scalar_physical_checks cs eff AccStore pa 8 pma_mmio_attrs))
        as [denied |] eqn:Hdenied.
      * eapply (scalar_exact_board_source_rvc_fp_store_access_fault_without_device_write
          initial_ram disk sectors i sys h s waiting final final_mem trace half fetch_txns tlb ic rs src imm
          (scalar_fault_address va pa denied) final_tlb Hmachine Hexit Htick Hwait Hnone Hfp Hfetch Hfetchbus Hdecode);
          [|exact Hrun].
        intros entry postfetch Hentry Hcache Hcontrols Hid.
        destruct (scalar_exact_board_sig_misaligned_store_first_pmp_fault_from_walk
          va pa denied (read_freg h src) postfetch entry final_tlb walk sys
          Halign Hrange Hdenied Hwalk Hbus Hsingle Hentry Hcache Hpaging Hsatp Hcontrols Hid Hpmp)
          as (body & ttrans & tr & _ & Hhart & Hbodycache & Hframe & Hvirtual & Hstore & Hrouted).
        exists body, walk, tr. exact (conj Hhart (conj Hbodycache (conj Hframe
          (conj Hvirtual (conj Hstore Hrouted))))).
      * destruct (scalar_sig_misaligned_store_first_native_rejected_or_platform pa Hpalign)
          as [Hrejected | [Hplatform Hwidth]].
        -- eapply (scalar_exact_board_source_rvc_fp_store_access_fault_without_device_write
             initial_ram disk sectors i sys h s waiting final final_mem trace half fetch_txns tlb ic rs src imm
             va final_tlb Hmachine Hexit Htick Hwait Hnone Hfp Hfetch Hfetchbus Hdecode);
             [|exact Hrun].
           intros entry postfetch Hentry Hcache Hcontrols Hid.
           destruct (scalar_exact_board_sig_misaligned_native_store_fault_from_walk
             va pa (read_freg h src) postfetch entry final_tlb walk sys
             Halign Hrange Hrejected Hdenied Hwalk Hbus Hsingle Hentry Hcache Hpaging Hsatp Hcontrols Hid Hpmp)
             as (body & tr & Hhart & Hbodycache & Hframe & Hvirtual & Hstore & Hrouted).
           eexists body, _, tr. exact (conj Hhart (conj Hbodycache (conj Hframe
             (conj Hvirtual (conj Hstore Hrouted))))).
        -- subst pa.
           assert (Hall : (pmp_check (csr_pmp cs) eff scalar_board_sig_platform_write_pa_focused W4 AccStore = true) /\
             (pmp_check (csr_pmp cs) eff (bv_add_Z scalar_board_sig_platform_write_pa_focused 4) W4 AccStore = true)).
           { change ((if pmp_check (csr_pmp cs) eff scalar_board_sig_platform_write_pa_focused W4 AccStore then
                if pmp_check (csr_pmp cs) eff (bv_add_Z scalar_board_sig_platform_write_pa_focused 4) W4 AccStore then
                  None else Some (bv_add_Z scalar_board_sig_platform_write_pa_focused 4)
                else Some scalar_board_sig_platform_write_pa_focused) = None) in Hdenied.
             destruct (pmp_check (csr_pmp cs) eff scalar_board_sig_platform_write_pa_focused W4 AccStore)
               eqn:Hlo; [|discriminate].
             destruct (pmp_check (csr_pmp cs) eff (bv_add_Z scalar_board_sig_platform_write_pa_focused 4) W4 AccStore)
               eqn:Hhi; [now split|discriminate]. }
           destruct Hall as [Hallow Hafter].
           exact (scalar_exact_board_source_rvc_fp_sig_platform_split_store_fault_step
             initial_ram disk sectors i sys h s waiting final final_mem trace half fetch_txns tlb ic rs src imm
             walk final_tlb Hmachine Hexit Htick Hwait Hnone Hfp Hfetch Hfetchbus Hdecode
             Hwalk Hbus Hallow Hafter Hrun).
  - destruct (is_aligned va W8) eqn:Halign.
    + assert (Hfault : (pmp_check (csr_pmp cs) eff pa W8 AccStore = false \/
          scalar_clint_native_register_rejected pa W8) ->
        scalar_exact_board_source_rvc_fp_aligned_clint_store_fault_case sys h).
      { intros Hfault.
        unfold scalar_exact_board_source_rvc_fp_aligned_clint_store_fault_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists half, fetch_txns, tlb, ic, rs, src, imm.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|].
        split; [exact Halign|]. exists pa, walk, final_tlb.
        exact (conj Hwalk (conj Hbus (conj Hclint Hfault))). }
      destruct (pmp_check (csr_pmp cs) eff pa W8 AccStore) eqn:Hallow.
      * unfold scalar_clint_native_register_rejected in *.
        destruct (sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) W8)
          as [native |] eqn:Hnative.
        -- eapply scalar_exact_board_source_rvc_fp_aligned_clint_store_success_step;
            [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
           unfold scalar_exact_board_source_rvc_fp_aligned_clint_store_success_case.
           split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
           exists half, fetch_txns, tlb, ic, rs, src, imm, pa, native, walk, final_tlb.
           split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|].
           split; [exact Halign|]. split; [exact Hplan|].
           split; [exact Hwalk|]. split; [exact Hbus|]. split; [exact Hclint|].
           split; [exact Hnative|]. split; [|exact Hallow].
           exact (scalar_exact_boundary_single_hart _ _ _ _ (proj2 (proj2 (proj1 Hmachine)))).
        -- eapply scalar_exact_board_source_rvc_fp_aligned_clint_store_fault_step;
            [exact Hmachine | exact Hexit | exact Htick | exact (Hfault (or_intror eq_refl)) | exact Hrun].
      * eapply scalar_exact_board_source_rvc_fp_aligned_clint_store_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | exact (Hfault (or_introl eq_refl)) | exact Hrun].
    + destruct (translation_active cs eff) eqn:Hactive.
      * eapply scalar_exact_board_source_rvc_fp_translated_misaligned_clint_store_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_rvc_fp_translated_misaligned_clint_store_fault_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists half, fetch_txns, tlb, ic, rs, src, imm, pa, walk, final_tlb.
        assert (Hpaged_plan : scalar_virtual_ranges true va W8 = [(va, 8%nat)]).
        { rewrite <- Hactive. exact Hplan. }
        exact (conj Hfetch (conj Hfetchbus (conj Hdecode (conj Halign (conj Hactive
          (conj Hpaged_plan (conj Hwalk (conj Hbus Hclint)))))))).
      * destruct (Hbare_walk eq_refl) as (_ & -> & _).
        eapply scalar_exact_board_source_rvc_fp_bare_misaligned_clint_store_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        unfold scalar_exact_board_source_rvc_fp_bare_misaligned_clint_store_fault_case.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists half, fetch_txns, tlb, ic, rs, src, imm.
        exact (conj Hfetch (conj Hfetchbus (conj Hdecode (conj Halign (conj Hactive Hclint))))).
  - assert (Hrange : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa 8 = true).
    { unfold sail_physical_byte_range. apply bool_decide_true.
      change (0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + 8 <= 0x100000000). exact Hram. }
    destruct (scalar_first_denied (scalar_physical_checks cs eff AccStore pa 8 pma_ram_attrs))
      as [fault |] eqn:Hdenied.
    + destruct (is_aligned va W8) eqn:Halign.
      * pose proof (scalar_exact_board_translated_store_alignment_eq cs priv tlb va walk pa final_tlb W8 Hwalk) as Hpa.
        rewrite Halign in Hpa.
        assert (Hpmp : pmp_check (csr_pmp cs) eff pa W8 AccStore = false).
        { assert (Hwidth : scalar_uniform_width pa (width_bytes W8) = W8).
          { unfold is_aligned in Hpa. apply bool_decide_eq_true_1 in Hpa.
            change (bv_unsigned pa mod 8 = 0) in Hpa.
            unfold scalar_uniform_width.
            now rewrite Hpa. }
          assert (Hodd : scalar_aligned_odd_range pa (width_bytes W8) = false).
          { unfold scalar_aligned_odd_range. cbn. now rewrite ?andb_false_r. }
          change (scalar_first_denied (scalar_physical_checks cs eff AccStore pa
            (width_bytes W8) pma_ram_attrs) = Some fault) in Hdenied.
          unfold scalar_physical_checks in Hdenied.
          rewrite Hwidth, Hodd in Hdenied.
          cbn [width_bytes] in Hdenied.
          rewrite Nat.div_same in Hdenied by lia.
          cbn [seq map] in Hdenied.
          rewrite bv_add_Z_0 in Hdenied.
          destruct (pmp_check (csr_pmp cs) eff pa W8 AccStore); [discriminate|reflexivity]. }
        eapply scalar_exact_board_source_rvc_fp_aligned_protection_store_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | exact (Halign_protect eq_refl (or_intror Hpmp)) | exact Hrun].
      * eapply scalar_exact_board_source_rvc_fp_singleton_misaligned_protection_store_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        apply Hmisalign_protect; [reflexivity|]. right. split; [exact Hrange|]. now exists fault.
    + eapply scalar_exact_board_rvc_fp_single_ram_store_source_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_rvc_fp_single_ram_store_source_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists half, fetch_txns, tlb, ic, rs, src, imm, pa, walk, final_tlb.
      exact (conj Hfetch (conj Hfetchbus (conj Hdecode (conj Hplan
        (conj Hwalk (conj Hbus (conj Hdenied (conj Hrange (Hcoherent walk pa final_tlb Hwalk Hrange Hdenied))))))))).
Qed.


Theorem scalar_exact_board_source_rvc_fp_singleton_store_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_rvc_fp_singleton_store_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_rvc_fp_singleton_store_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
