(** * Source replay for a compressed store split after a low RAM write *)
From Stdlib Require Import FunctionalExtensionality Lia List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Platform Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus MacroSchedule
  ICacheBoundary SailScalarPhysicalBus ScalarAccessFpLoadExecution
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaSourceLabelledProjection
  SailMacro SailMacroOutcome SailRun BoundaryOutcomeAgreement SeqMacroOutcome
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaRvcClintLowStoreHighClassification
  ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaRvcFpRamRamStoreSource
  ScalarAccessBoardExactPmaRvcFpRamLowSigHighStoreSourceRoute
  ScalarAccessBoardExactPmaRvcFpRamLowStoreSourceRoute
  ScalarAccessBoardExactPmaRvcFpRamRamStoreSchedule
  ScalarAccessBoardExactPmaSourceRvcFpRamLowHighTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpRamLowHighStoreProtectionFaultSchedule.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslatedSecondStoreCases
  ScalarAccessSourceTranslationTotal ScalarAccessBoardExactPmaTranslatedHighStoreRangePmaCases
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondRange
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaSourceRvcFpRamLowHighClintProtectionFaultSchedule
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreRangeNonstandard
  ScalarAccessBoardExactPmaSourceRvcFpRamLowClintHighNativeFaultSchedule
  RunnerScalarWriteRangesSound.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Local Lemma scalar_clint_store_checks_allowed cs eff pa len :
  (0 < len)%nat ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_mmio_attrs) = None ->
  scalar_aligned_odd_range pa len = false /\
  forall i, (i < len / width_bytes (scalar_uniform_width pa len))%nat ->
    pmp_check (csr_pmp cs) eff
      (bv_add_Z pa (Z.of_nat i * width_bytes_Z (scalar_uniform_width pa len)))
      (scalar_uniform_width pa len) AccStore = true.
Proof.
  intros Hlen Hall.
  destruct (scalar_aligned_odd_range pa len) eqn:Hodd.
  { pose proof (scalar_clint_aligned_nonstandard_first_denied cs eff pa len AccStore
      Hlen Hodd) as Hdenied. congruence. }
  split; [reflexivity|].
  apply scalar_first_denied_none_all_allowed in Hall.
  unfold scalar_physical_checks in Hall. rewrite Hodd in Hall.
  intros i Hi.
  apply Forall_forall with (x :=
    (bv_add_Z pa (Z.of_nat (i * width_bytes (scalar_uniform_width pa len))),
     scalar_uniform_width pa len,
     pmp_check (csr_pmp cs) eff
       (bv_add_Z pa (Z.of_nat (i * width_bytes (scalar_uniform_width pa len))))
       (scalar_uniform_width pa len) AccStore)) in Hall.
  - cbn beta iota in Hall. now rewrite Nat2Z.inj_mul in Hall.
  - apply in_map_iff. exists i. split; [reflexivity|]. apply in_seq. lia.
Qed.

Definition scalar_exact_board_rvc_fp_ram_low_split_store_source_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists half fetch_txns tlb ic rs src (imm : bv 12),
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
        decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) /\
        let va := bv_add (read_xreg h rs) (sext64 imm) in
        let w := scalar_fp_access_width Fp64 in
        let cs := hart_csr h in
        let priv := hart_priv h in
        let eff := effective_priv cs priv AccStore in
        is_aligned va w = false /\
        translation_active cs eff = true /\
        exists len second pa_low walk_low tlb_mid,
          let ram_after := mem_write_bytes (sys_ram sys) pa_low
            (firstn len (word_to_le_bytes W8 (read_freg h src))) in
          scalar_virtual_ranges true va W8 = [(va, len); second] /\
          translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low tlb_mid) /\
          scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low len pma_ram_attrs) = None /\
          sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low len = true /\
          bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
          (icache_byte_matches_ram (sys_ram sys) ic -> icache_byte_matches_ram ram_after ic) /\
          (forall walk_high pa_high tlb_data,
            translate_addr_direct cfg cs tlb_mid priv AccStore (fst second) walk_high
              (TransOk pa_high tlb_data) ->
            sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high (snd second) = true ->
            scalar_first_denied
              (scalar_physical_checks cs eff AccStore pa_high (snd second) pma_ram_attrs) = None ->
            icache_byte_matches_ram (sys_ram sys) ic ->
            icache_byte_matches_ram
              (mem_write_bytes ram_after pa_high (skipn len (word_to_le_bytes W8 (read_freg h src)))) ic).

Theorem scalar_exact_board_rvc_fp_ram_low_split_store_source_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_rvc_fp_ram_low_split_store_source_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros Hmachine Hexit Htick Hcase Hrun.
  pose proof (proj2 (proj2 (proj1 Hmachine))) as Hboundary.
  destruct Hcase
    as (Hwait & Hnone & Hfp & half & fetch_txns & tlb & ic & rs & src & imm
      & Hfetch & Hbus & Hdecode & Halign & Hactive & len & second & pa_low
      & walk_low & tlb_mid & Hplan & Hlow & Hallow_low & Hrange_low
      & Hwalk_low & Hpreserve & Hpreserve_high).
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (eff := effective_priv cs priv AccStore) in *.
  set (ram_after := mem_write_bytes (sys_ram sys) pa_low
    (firstn len (word_to_le_bytes W8 (read_freg h src)))) in *.
  destruct (scalar_sail_board_direct_translation_total 0x80000000 0 cs tlb_mid priv AccStore
    (fst second) ram_after ltac:(split; [reflexivity | apply Z.le_refl]))
    as (walk_high & result & Hhigh & Hwalk_high & _).
  destruct (scalar_paged_two_range_split va W8 len second Hplan) as (Hfirst & Hsplit & Hsecond).
  change (0 < Z.of_nat len < 8) in Hfirst.
  destruct result as [pa_high tlb_data | exc].
  - pose proof (scalar_paged_second_range_page_aligned va W8 len second Hplan) as Hva.
    pose proof (scalar_direct_translation_page_offset cfg cs priv AccStore tlb_mid
      (fst second) walk_high pa_high tlb_data Hhigh) as Hpa.
    assert (Hpa0 : bv_unsigned pa_high mod 4096 = 0) by (etransitivity; [exact Hpa|exact Hva]).
    assert (Hwidth : (0 < snd second < 8)%nat).
    { pose proof (f_equal snd Hsecond) as Hlen.
      change (snd second = (8 - len)%nat) in Hlen. lia. }
    destruct (scalar_exact_board_page_aligned_high_store_pma_cases pa_high (Z.of_nat (snd second))
      ltac:(lia) Hpa0) as [Hpma | [(_ & Hsig) | [(_ & Hclint) | (_ & Hram)]]].
    + eapply scalar_exact_board_source_rvc_fp_ram_low_high_store_protection_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists half, fetch_txns, tlb, ic, rs, src, imm.
      split; [exact Hfetch|]. split; [exact Hbus|]. split; [exact Hdecode|].
      split; [exact Halign|]. split; [exact Hactive|].
      exists len, second, pa_low, pa_high, walk_low, walk_high, tlb_mid, tlb_data.
      repeat (first [assumption | progress split]). now left.
    + assert (Hsig_range : range_contains sail_sig_base sail_sig_size pa_high W4 = true).
      { rewrite Hsig. vm_compute. reflexivity. }
      eapply scalar_exact_board_rvc_fp_ram_low_sig_high_store_source_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists half, fetch_txns, tlb, ic, rs, src, imm.
      split; [exact Hfetch|]. split; [exact Hbus|]. split; [exact Hdecode|].
      split; [exact Halign|]. split; [exact Hactive|].
      exists len, second, pa_low, pa_high, walk_low, walk_high, tlb_mid, tlb_data.
      repeat (first [assumption | progress split]).
    + destruct (scalar_first_denied
        (scalar_physical_checks cs eff AccStore pa_high (snd second) pma_mmio_attrs))
        as [fault|] eqn:Hall.
      * eapply scalar_exact_board_source_rvc_fp_ram_low_high_clint_protection_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists half, fetch_txns, tlb, ic, rs, src, imm, len, second, pa_low, pa_high,
          fault, tlb_mid, tlb_data, walk_low, walk_high.
        repeat (first [assumption | progress split]).
      * destruct (sail_clint_register_width 0xC0000 (bv_unsigned pa_high - 0x02000000)
          (scalar_uniform_width pa_high (snd second))) eqn:Hdecode_clint.
        -- assert (Hnotreject : ~ scalar_clint_native_register_rejected pa_high
              (scalar_uniform_width pa_high (snd second))).
           { unfold scalar_clint_native_register_rejected. rewrite Hdecode_clint. discriminate. }
           destruct (scalar_clint_translated_accepted_second_range cfg cs priv AccStore tlb_mid
             va W8 len second walk_high pa_high tlb_data Hplan Hhigh Hclint Hnotreject)
             as (_ & Hlen & Hlen_high & Hclint_word).
           subst len.
           eapply scalar_exact_board_rvc_fp_ram_low_store_source_step;
             [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
           split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
           exists half, fetch_txns, tlb, ic, rs, src, imm.
           split; [exact Hfetch|]. split; [exact Hbus|]. split; [exact Hdecode|].
           split; [exact Halign|]. split; [exact Hactive|].
           exists second, pa_low, walk_low, tlb_mid.
           repeat (first [assumption | progress split]).
           intros walk_h pa_h tlb_h Htrans Hrange_h Hall_h Hcache.
           apply (Hpreserve_high walk_h pa_h tlb_h Htrans); try exact Hcache.
           ++ exact (eq_ind_r (fun n => sail_physical_byte_range (vb_ram_base board)
                 (vb_ram_size board) pa_h n = true) Hrange_h Hlen_high).
           ++ exact (eq_ind_r (fun n => scalar_first_denied
                 (scalar_physical_checks cs eff AccStore pa_h n pma_ram_attrs) = None)
                 Hall_h Hlen_high).
        -- destruct (scalar_clint_store_checks_allowed cs eff pa_high
             (snd second) ltac:(lia) Hall) as (Hodd & Hallpmp).
           assert (Hreject : scalar_clint_native_register_rejected pa_high
             (scalar_uniform_width pa_high (snd second))) by exact Hdecode_clint.
           eapply scalar_exact_board_source_rvc_fp_ram_low_clint_high_store_native_fault_step;
             [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
           split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
           exists half, fetch_txns, tlb, ic, rs, src, imm, len, second, pa_low, pa_high,
             tlb_mid, tlb_data, walk_low, walk_high.
           repeat (first [assumption | progress split]).
    + assert (Hrange : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board)
        pa_high (snd second) = true).
      { unfold sail_physical_byte_range. apply bool_decide_eq_true. exact Hram. }
      destruct (scalar_first_denied
        (scalar_physical_checks cs eff AccStore pa_high (snd second) pma_ram_attrs))
        as [fault|] eqn:Hall.
      * eapply scalar_exact_board_source_rvc_fp_ram_low_high_store_protection_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists half, fetch_txns, tlb, ic, rs, src, imm.
        split; [exact Hfetch|]. split; [exact Hbus|]. split; [exact Hdecode|].
        split; [exact Halign|]. split; [exact Hactive|].
        exists len, second, pa_low, pa_high, walk_low, walk_high, tlb_mid, tlb_data.
        repeat (first [assumption | progress split]).
        right. exists fault. exact (conj Hrange Hall).
      * pose proof (Hpreserve_high walk_high pa_high tlb_data Hhigh Hrange Hall) as Hcache_final.
        rewrite Hsecond in Hplan, Hhigh, Hrange, Hall.
        eapply (@scalar_exact_board_rvc_fp_ram_ram_store_source_step SailFloatOps);
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists half, fetch_txns, tlb, ic, rs, src, imm, (Z.of_nat len), pa_low, pa_high,
          walk_low, walk_high, tlb_mid, tlb_data.
        rewrite !Nat2Z.id.
        replace (Z.to_nat (8 - Z.of_nat len)) with ((8 - len)%nat) by lia.
        repeat (first [assumption | progress split]).
  - rewrite Hsecond in Hplan, Hhigh.
    eapply scalar_exact_board_source_rvc_fp_ram_low_high_translation_fault_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists half, fetch_txns, tlb, ic, rs, src, imm, (Z.of_nat len), pa_low, tlb_mid,
      exc, walk_low, walk_high.
    rewrite !Nat2Z.id.
    replace (Z.to_nat (8 - Z.of_nat len)) with ((8 - len)%nat) by lia.
    repeat (first [assumption | progress split]).
Qed.
