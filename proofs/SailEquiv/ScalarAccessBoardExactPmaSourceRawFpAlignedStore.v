(** * Source-driven dispatch for aligned FSW and FSD *)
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
  ScalarAccessAlignedVirtualLoad ScalarAccessRawFpMemoryEncoding
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStore
  ScalarAccessBoardExactPmaStorePmaCases
  ScalarAccessBoardExactPmaSigStoreDecode
  ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaSourceRawFpStoreFirstTranslationTrap
  ScalarAccessBoardExactPmaSourceRawFpAlignedProtectionStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpAlignedClintStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpAlignedClintStoreSchedule
  ScalarAccessBoardExactPmaSourceRawFpAlignedSigStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpAlignedSigStoreSchedule
  ScalarAccessBoardExactPmaSourceRawFpSingleRamStoreSchedule.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaSourceRawFpAlignedSigFswFaultSchedule.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_fp_aligned_store_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists raw fetch_txns tlb ic fmt,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    bv_extract 0 7 raw = Z_to_bv 7 0x27 /\
    bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt /\
    let rs := bv_extract 15 5 raw in
    let src := bv_extract 20 5 raw in
    let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
    let w := scalar_fp_access_width fmt in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccStore in
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    is_aligned va w = true /\
    (forall walk pa tlb_data,
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) ->
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = true ->
      scalar_first_denied (scalar_physical_checks cs eff AccStore pa (width_bytes w) pma_ram_attrs) = None ->
      icache_byte_matches_ram (sys_ram sys) ic ->
      icache_byte_matches_ram (mem_write_bytes (sys_ram sys) pa
        (word_to_le_bytes w (read_freg h src))) ic).


Definition scalar_exact_board_source_raw_fp_aligned_store_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) ->
    scalar_exact_board_source_raw_fp_aligned_store_case sys h.

Theorem scalar_exact_board_source_raw_fp_aligned_store_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_raw_fp_aligned_store_case sys h ->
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
     Hfetch & Hfetchbus & Hopcode & Hwidth & Halign & Hcoherent).
  set (rs := bv_extract 15 5 raw).
  set (src := bv_extract 20 5 raw).
  set (imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)).
  set (w := scalar_fp_access_width fmt).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccStore).
  destruct (scalar_sail_board_direct_translation_total 0x80000000 0 cs tlb priv
    AccStore va (sys_ram sys) ltac:(split; [reflexivity | apply Z.le_refl]))
    as (walk & result & Hwalk & Hbus & _).
  destruct result as [pa final_tlb | exc].
  2: {
    eapply scalar_exact_board_source_raw_fp_store_first_translation_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    unfold scalar_exact_board_source_raw_fp_store_first_translation_case.
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists raw, fetch_txns, tlb, ic, fmt, exc, walk.
    split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|]. split; [exact Hwidth|].
    exact (conj Hwalk Hbus). }
  assert (Hbare_walk : translation_active cs eff = false ->
    walk = [] /\ pa = va /\ final_tlb = tlb).
  { intro Hactive. destruct (scalar_source_direct_translation_ram_deterministic
          (vb_ram_base board) (vb_ram_size board) (sys_ram sys) cfg cs tlb priv AccStore va
          walk (TransOk pa final_tlb) [] (TransOk va tlb)
          Hwalk (TransDirect_Bare cfg cs tlb priv AccStore va Hactive) Hbus ltac:(constructor))
          as [Hevents Hresult].
    inversion Hresult; now repeat split. }
  assert (Halign_protect :
    (pma_check_range cfg pa (width_bytes_Z w) AccStore false false = None \/
     pmp_check (csr_pmp cs) eff pa w AccStore = false) ->
    scalar_exact_board_source_raw_fp_aligned_protection_store_fault_case sys h).
  { intros Hdenied.
    unfold scalar_exact_board_source_raw_fp_aligned_protection_store_fault_case.
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists raw, fetch_txns, tlb, ic, fmt.
    split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|]. split; [exact Hwidth|].
    split; [exact Halign|]. exists walk, final_tlb.
    destruct (translation_active cs eff) eqn:Hactive.
    - right. split; [exact Hactive|]. exists pa. exact (conj Hwalk (conj Hbus Hdenied)).
    - pose proof (Hbare_walk eq_refl) as Hbare.
      destruct Hbare as (-> & -> & ->).
      left. split; [exact Hactive|]. split; [reflexivity|]. split; [reflexivity|].
      destruct Hdenied as [Hpma | Hpmp]; [now right | now left]. }
  assert (Hpa_align : is_aligned pa w = true).
  { rewrite (scalar_exact_board_translated_store_alignment_eq cs priv tlb va walk pa final_tlb w Hwalk).
    exact Halign. }
  assert (Hplan : scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)]).
  { apply scalar_virtual_ranges_aligned. exact Halign. }
  assert (Hlen : 0 < width_bytes_Z w) by (destruct fmt; reflexivity).
  destruct (scalar_exact_board_store_pma_cases pa (width_bytes_Z w) Hlen)
    as [Hpma | [[Hpma Hsig] | [[Hpma Hclint] | [Hpma Hram]]]].
  - eapply scalar_exact_board_source_raw_fp_aligned_protection_store_fault_step;
      [exact Hmachine | exact Hexit | exact Htick | exact (Halign_protect (or_introl Hpma)) | exact Hrun].
  - destruct (pmp_check (csr_pmp cs) eff pa w AccStore) eqn:Hallow.
    2: { eapply scalar_exact_board_source_raw_fp_aligned_protection_store_fault_step;
           [exact Hmachine | exact Hexit | exact Htick | exact (Halign_protect (or_intror eq_refl)) | exact Hrun]. }
    destruct fmt.
    + change (is_aligned va W4 = true) in Halign.
      change (pmp_check (csr_pmp cs) eff pa W4 AccStore = true) in Hallow.
      assert (Hserved : forall sig,
        ((pa = scalar_board_sig_platform_write_pa_focused /\
         sail_sig_platform_write (sys_sig sys) (zext64 (scalar_store_payload W4 (read_freg h src))) = Some sig) \/
         (pa = scalar_board_sig_version_write_pa_focused /\ sig = sys_sig sys)) ->
        scalar_exact_board_source_raw_fp_aligned_sig_store_case sys h).
      { intros sig Hwrite.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists raw, fetch_txns, tlb, ic, pa, sig.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|]. split; [exact Hwidth|].
        split; [exact Hwrite|]. split; [exact Hallow|].
        destruct (translation_active cs eff) eqn:Hactive.
        - right. exists walk, final_tlb. exact (conj Hactive (conj Halign (conj Hwalk Hbus))).
        - left. destruct (Hbare_walk eq_refl) as (_ & Hpa & _). now split. }
      assert (Hsig_fault :
        (scalar_sig_native_store_target pa W4 = ScalarSigRejected \/
          (pa = scalar_board_sig_platform_write_pa_focused /\
           scalar_sig_native_store_target pa W4 = ScalarSigPlatform /\
           sail_sig_platform_write (sys_sig sys)
             (zext64 (scalar_store_payload W4 (read_freg h src))) = None)) ->
        scalar_exact_board_source_raw_fp_aligned_sig_fsw_fault_case sys h).
      { intros Hfault.
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists raw, fetch_txns, tlb, ic, pa, walk, final_tlb.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|].
        split; [exact Hwidth|]. split; [exact Halign|]. split.
        - destruct (translation_active cs eff) eqn:Hactive.
          + right. exact (conj Hactive (conj Hwalk Hbus)).
          + left. destruct (Hbare_walk eq_refl) as (Hwalk_nil & Hpa & Htlb).
            exact (conj Hactive (conj Hpa (conj Hwalk_nil Htlb))).
        - split; [unfold range_contains; apply bool_decide_true; exact Hsig|].
          exact (conj Hallow Hfault). }
      destruct (scalar_sig_native_store_target pa W4) eqn:Htarget.
      * apply scalar_sig_native_store_version in Htarget as [Htarget _].
        eapply scalar_exact_board_source_raw_fp_aligned_sig_store_step;
          [exact Hmachine | exact Hexit | exact Htick | exact (Hserved _ (or_intror (conj Htarget eq_refl))) | exact Hrun].
      * pose proof Htarget as Hplatform.
        apply scalar_sig_native_store_platform in Hplatform as [Hplatform _].
        destruct (sail_sig_platform_write (sys_sig sys) (zext64 (scalar_store_payload W4 (read_freg h src))))
          as [sig|] eqn:Hwrite.
        -- eapply scalar_exact_board_source_raw_fp_aligned_sig_store_step;
             [exact Hmachine | exact Hexit | exact Htick | exact (Hserved sig (or_introl (conj Hplatform eq_refl))) | exact Hrun].
        -- eapply scalar_exact_board_source_raw_fp_aligned_sig_fsw_fault_step;
             [exact Hmachine | exact Hexit | exact Htick |
              exact (Hsig_fault (or_intror (conj Hplatform (conj eq_refl eq_refl)))) | exact Hrun].
      * eapply scalar_exact_board_source_raw_fp_aligned_sig_fsw_fault_step;
          [exact Hmachine | exact Hexit | exact Htick |
           exact (Hsig_fault (or_introl eq_refl)) | exact Hrun].

    + eapply scalar_exact_board_source_raw_fp_aligned_sig_fsd_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists raw, fetch_txns, tlb, ic, pa, walk, final_tlb.
      split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|]. split; [exact Hwidth|].
      split; [exact Halign|]. split.
      { destruct (translation_active cs eff) eqn:Hactive.
        - right. exact (conj Hactive (conj Hwalk Hbus)).
        - left. destruct (Hbare_walk eq_refl) as (Hwalk_nil & Hpa & Htlb).
          exact (conj Hactive (conj Hpa (conj Hwalk_nil Htlb))). }
      split; [unfold range_contains; apply bool_decide_true; exact Hsig|].
      exact (conj Hallow eq_refl).
  - destruct (pmp_check (csr_pmp cs) eff pa w AccStore) eqn:Hallow.
    + destruct (sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w)
        as [native |] eqn:Hnative.
      * eapply scalar_exact_board_source_raw_fp_aligned_clint_store_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists raw, fetch_txns, tlb, ic, fmt, pa, native, walk, final_tlb.
        exact (conj Hfetch (conj Hfetchbus (conj Hopcode (conj Hwidth
          (conj Halign (conj Hwalk (conj Hbus (conj Hclint (conj Hnative Hallow))))))))).
      * eapply scalar_exact_board_source_raw_fp_aligned_clint_store_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists raw, fetch_txns, tlb, ic, fmt.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|]. split; [exact Hwidth|].
        split; [exact Halign|]. exists pa, walk, final_tlb.
        exact (conj Hwalk (conj Hbus (conj Hclint (or_intror Hnative)))).
    + eapply scalar_exact_board_source_raw_fp_aligned_protection_store_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | exact (Halign_protect (or_intror eq_refl)) | exact Hrun].
  - assert (Hrange : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = true).
    { unfold sail_physical_byte_range. apply bool_decide_true.
      change (0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + width_bytes_Z w <= 0x100000000).
      exact Hram. }
    destruct (pmp_check (csr_pmp cs) eff pa w AccStore) eqn:Hallow.
    2: { eapply scalar_exact_board_source_raw_fp_aligned_protection_store_fault_step;
           [exact Hmachine | exact Hexit | exact Htick | exact (Halign_protect (or_intror eq_refl)) | exact Hrun]. }
    assert (Hdenied : scalar_first_denied
      (scalar_physical_checks cs eff AccStore pa (width_bytes w) pma_ram_attrs) = None).
    { rewrite (ScalarAccessAlignedRange.scalar_aligned_checks_are_single cs eff AccStore pa w pma_ram_attrs
        Hpa_align), Hallow. reflexivity. }
    eapply scalar_exact_board_source_raw_fp_single_ram_store_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists raw, fetch_txns, tlb, ic, fmt, pa, walk, final_tlb.
    exact (conj Hfetch (conj Hfetchbus (conj Hopcode (conj Hwidth (conj Hplan (conj Hwalk
      (conj Hbus (conj Hdenied (conj Hrange (Hcoherent walk pa final_tlb Hwalk Hrange Hdenied)))))))))).
Qed.

Theorem scalar_exact_board_source_raw_fp_aligned_store_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_aligned_store_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_fp_aligned_store_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
