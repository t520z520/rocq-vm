(** * Total raw FP store replay after the low RAM fragment commits *)
From Stdlib Require Import Classical_Prop FunctionalExtensionality Lia List ZArith.
From stdpp Require Import decidable gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords MachineWord.
From RocqVM.Base Require Import Platform Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Decode Ast CSR Hart Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardMachinePmmFramedChain SailMacro SailMacroOutcome SailRun BoundaryOutcomeAgreement
  SeqMacroOutcome ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessRawFpMemoryEncoding
  ScalarAccessBoardExactPmaFetchCoherence ICacheBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessSourceTranslationTotal ScalarAccessGeometry ScalarAccessFpLoadExecution
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry
  ScalarAccessBoardExactPmaTranslatedHighStoreRangePmaCases
  ScalarAccessBoardExactPmaTranslatedHighSigStoreDispatchGeometry ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaSourceRawFpRamLowHighTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpRamLowHighStoreProtectionFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpRamLowClintHighStoreAccessFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpRamLowClintHighStoreDeviceFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpRamLowClintHighStoreSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawFpRamLowSigHighStoreAccessFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpRamLowSigHighStoreDeviceFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpRamLowSigHighStoreSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawFpRamRamStoreSchedule.
From RocqVMProofs.SailEquiv Require Import RunnerScalarWriteRangesSound
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreRangeNonstandard
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondRange
  ScalarAccessBoardExactPmaClintNarrowWindowSource.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_source_raw_fp_ram_low_split_store_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists (raw : bv 32) fetch_txns tlb ic fmt,
    let rs := bv_extract 15 5 raw in
    let src := bv_extract 20 5 raw in
    let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let w := scalar_fp_access_width fmt in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccStore in
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    bv_extract 0 7 raw = Z_to_bv 7 0x27 /\
    bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt /\
    is_aligned va w = false /\
    translation_active cs eff = true /\
    exists len second pa_low walk_low tlb_mid,
      scalar_virtual_ranges true va w = [(va, len); second] /\
      translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low tlb_mid) /\
      scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low len pma_ram_attrs) = None /\
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low len = true /\
      bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
      (icache_byte_matches_ram (sys_ram sys) ic ->
        icache_byte_matches_ram
          (mem_write_bytes (sys_ram sys) pa_low
            (firstn len (word_to_le_bytes w (read_freg h src)))) ic) /\
      (forall walk_high pa_high tlb_data,
        translate_addr_direct cfg cs tlb_mid priv AccStore (fst second) walk_high
          (TransOk pa_high tlb_data) ->
        sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high (snd second) = true ->
        scalar_first_denied
          (scalar_physical_checks cs eff AccStore pa_high (snd second) pma_ram_attrs) = None ->
        icache_byte_matches_ram (sys_ram sys) ic ->
        icache_byte_matches_ram
          (mem_write_bytes
            (mem_write_bytes (sys_ram sys) pa_low
              (firstn len (word_to_le_bytes w (read_freg h src))))
            pa_high (skipn len (word_to_le_bytes w (read_freg h src)))) ic).

Theorem scalar_exact_board_source_raw_fp_ram_low_split_store_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_raw_fp_ram_low_split_store_case sys h ->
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
  destruct Hcase as (Hwait & Hnone & Hfp & raw & fetch_txns & tlb & ic & fmt &
    Hfetch & Hfetchbus & Hopcode & Hfunct3 & Halign & Hactive & len & second & pa_low &
    walk_low & tlb_mid & Hplan & Hlow & Hallowed & Hrange & Hwalk_low & Hcache_low & Hcache_high).
  set (rs := bv_extract 15 5 raw) in *.
  set (src := bv_extract 20 5 raw) in *.
  set (imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)) in *.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (w := scalar_fp_access_width fmt) in *.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (eff := effective_priv cs priv AccStore) in *.
  set (ram_after := mem_write_bytes (sys_ram sys) pa_low
    (firstn len (word_to_le_bytes w (read_freg h src)))) in *.
  change (scalar_virtual_ranges true va w = [(va, len); second]) in Hplan.
  destruct (scalar_paged_two_range_split va w len second Hplan)
    as (Hfirst & Hsplit & Hsecond).
  assert (Hwidth : 1 <= width_bytes_Z w <= 8) by (destruct fmt; cbv [w scalar_fp_access_width width_bytes_Z width_bytes]; lia).
  assert (Hfirst_page : Z.of_nat len = scalar_first_page_bytes (bv_unsigned va) (width_bytes_Z w)).
  { pose proof (sail_scalar_page_split va (width_bytes_Z w) Hwidth) as Hpage.
    rewrite Hsplit in Hpage. now injection Hpage. }
  pose proof (f_equal fst Hsecond) as Hsecondva.
  change (fst second = @add_vec_int 64 va (Z.of_nat len)) in Hsecondva.
  assert (Hsecondlength : snd second = Z.to_nat (width_bytes_Z w - Z.of_nat len)).
  { rewrite Hsecond. cbn [snd]. change (width_bytes_Z w) with (Z.of_nat (width_bytes w)) in *.
    rewrite <- Nat2Z.inj_sub by lia. now rewrite Nat2Z.id. }
  assert (Hsize : 0 < Z.of_nat (snd second)).
  { rewrite Hsecondlength, Z2Nat.id by lia. lia. }
  assert (Hfixed_tick : input_tick i = (fun _ => true)).
  { apply functional_extensionality. exact Htick. }
  destruct (scalar_sail_board_direct_translation_total 0x80000000 0 cs tlb_mid priv
    AccStore (fst second) ram_after ltac:(split; [reflexivity | apply Z.le_refl]))
    as (walk_high & result & Hhigh & Hwalk_high & _).
  destruct result as [pa_high tlb_data | exc].
  - assert (Hprotect :
      (pma_check_range cfg pa_high (Z.of_nat (snd second)) AccStore false false = None \/
       exists fault, sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high (snd second) = true /\
         scalar_first_denied (scalar_physical_checks cs eff AccStore pa_high (snd second) pma_ram_attrs) = Some fault) ->
      scalar_exact_board_source_raw_fp_ram_low_high_store_protection_fault_case sys h).
    { intro Hfault. split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists raw, fetch_txns, tlb, ic, fmt.
      split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|].
      split; [exact Hfunct3|]. split; [exact Halign|]. split; [exact Hactive|].
      exists len, second, pa_low, pa_high, walk_low, walk_high, tlb_mid, tlb_data.
      exact (conj Hplan (conj Hlow (conj Hallowed (conj Hrange (conj Hhigh
        (conj Hfault (conj Hwalk_low (conj Hwalk_high Hcache_low)))))))). }
    pose proof (scalar_paged_second_range_page_aligned va w len second Hplan) as Hva.
    pose proof (scalar_direct_translation_page_offset cfg cs priv AccStore tlb_mid
      (fst second) walk_high pa_high tlb_data Hhigh) as Hpa.
    change (bv_unsigned (fst second) mod 4096 = 0) in Hva.
    change (bv_unsigned pa_high mod 4096 = bv_unsigned (fst second) mod 4096) in Hpa.
    rewrite Hva in Hpa.
    destruct (scalar_exact_board_page_aligned_high_store_pma_cases pa_high
      (Z.of_nat (snd second)) Hsize Hpa)
      as [Hpma | [(Hpma & Hsig) | [(Hpma & Hclint) | (Hpma & Hram)]]].
    + eapply scalar_exact_board_source_raw_fp_ram_low_high_store_protection_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | apply Hprotect; now left | exact Hrun].
    + (* SIG branch *)
      subst pa_high.
      assert (Hsig_range : range_contains sail_sig_base sail_sig_size
          scalar_board_sig_version_write_pa_focused W4 = true).
      { vm_compute. reflexivity. }
      assert (Hsig_size : (0 < snd second < 8)%nat).
      { destruct (scalar_paged_two_range_split va w len second Hplan) as (Hfirst_sig & _ & Hsecond_sig).
        destruct w; cbv [width_bytes width_bytes_Z] in *; lia. }
      pose proof (scalar_sig_version_store_range_cases cs eff (snd second) Hsig_size)
        as Hsig_admission.
      change (scalar_sig_version_store_range_admission (snd second)
        (scalar_first_denied
          (scalar_physical_checks cs eff AccStore scalar_board_sig_version_write_pa_focused
            (snd second) pma_mmio_attrs))) in Hsig_admission.
      destruct Hsig_admission as
        [[Hsize4 Hallow4] | [[Hsize4 Hdeny4] | [[Hother Hallow_other] |
        [[Hodd Hdeny_odd] | [[Hsmall Hdeny_small] | [Hlarge Hdeny_large]]]]]].
      * (* The only permitted 4-byte SIG fragment is the FSD, 4+4 split. *)
        assert (Hfmt64 : fmt = Fp64).
        { destruct fmt; [|reflexivity].
          change (scalar_virtual_ranges true va W4 = [(va, len); second]) in Hplan.
          destruct (scalar_paged_two_range_split va W4 len second Hplan)
            as (Hfirst_fmt & _ & Hsecond_fmt).
          rewrite Hsecond_fmt in Hsize4.
          change (0 < Z.of_nat len < 4) in Hfirst_fmt.
          change ((4 - len)%nat = 4%nat) in Hsize4. exfalso. lia. }
        subst fmt.
        assert (Hlen4 : len = 4%nat).
        { pose proof (scalar_paged_two_range_split va W8 len second Hplan)
            as (Hfirst_len & _ & Hsecond_len).
          rewrite Hsecond_len in Hsize4.
          change (0 < Z.of_nat len < 8) in Hfirst_len.
          change ((8 - len)%nat = 4%nat) in Hsize4. lia. }
        assert (Hpmp_allow : pmp_check (csr_pmp cs) eff
            scalar_board_sig_version_write_pa_focused W4 AccStore = true).
        { rewrite Hsize4 in Hallow4.
          replace (scalar_first_denied (scalar_physical_checks cs eff AccStore
            scalar_board_sig_version_write_pa_focused 4 pma_mmio_attrs)) with
            (if pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused
              W4 AccStore then None else Some scalar_board_sig_version_write_pa_focused)
            in Hallow4 by reflexivity.
          destruct (pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused W4 AccStore);
            congruence. }
        subst len.
        change (translate_addr_direct cfg cs tlb priv AccStore va walk_low
          (TransOk pa_low tlb_mid)) in Hlow.
        change (translate_addr_direct cfg cs tlb_mid priv AccStore (fst second)
          walk_high (TransOk scalar_board_sig_version_write_pa_focused tlb_data)) in Hhigh.
        change (bus_txns_step ram_bus walk_high ram_after ram_after) in Hwalk_high.
        eapply (@scalar_exact_board_source_raw_fp_ram_low_sig_high_store_success_step SailFloatOps);
          [exact Hmachine | exact Hexit | exact Hfixed_tick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists raw, fetch_txns, tlb, ic, second, pa_low,
          scalar_board_sig_version_write_pa_focused, walk_low, walk_high, tlb_mid, tlb_data.
        unfold w in Hplan. cbn [scalar_fp_access_width] in Hplan.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|].
        split; [exact Hfunct3|]. split; [exact Halign|]. split; [exact Hactive|].
        split; [exact Hplan|]. split; [exact Hlow|]. split; [exact Hallowed|].
        split; [exact Hrange|]. split; [exact Hhigh|]. split; [exact Hsig_range|].
        split; [exact Hpmp_allow|]. split; [exact Hwalk_low|].
        split; [exact Hwalk_high|]. exact Hcache_low.
      * (* The implemented W4 access is rejected by PMP. *)
        assert (Hpmp_deny : pmp_check (csr_pmp cs) eff
            scalar_board_sig_version_write_pa_focused W4 AccStore = false).
        { rewrite Hsize4 in Hdeny4.
          replace (scalar_first_denied (scalar_physical_checks cs eff AccStore
            scalar_board_sig_version_write_pa_focused 4 pma_mmio_attrs)) with
            (if pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused
              W4 AccStore then None else Some scalar_board_sig_version_write_pa_focused)
            in Hdeny4 by reflexivity.
          destruct (pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused W4 AccStore);
            congruence. }
        eapply scalar_exact_board_source_raw_fp_ram_low_sig_high_store_access_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists raw, fetch_txns, tlb, ic, fmt.
        repeat (first [assumption | progress split]).
        exists len, second, pa_low, scalar_board_sig_version_write_pa_focused,
          walk_low, walk_high, tlb_mid, tlb_data.
        repeat (first [assumption | progress split]).
        right; right; right; left. split; [exact Hsize4|exact Hpmp_deny].
      * (* Allowed narrow/tail fragments are source access faults. *)
        eapply scalar_exact_board_source_raw_fp_ram_low_sig_high_store_access_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists raw, fetch_txns, tlb, ic, fmt.
        repeat (first [assumption | progress split]).
        exists len, second, pa_low, scalar_board_sig_version_write_pa_focused,
          walk_low, walk_high, tlb_mid, tlb_data.
        repeat (first [assumption | progress split]).
        destruct Hother as [Hnarrow1|[Hnarrow2|[Htail5|Htail7]]].
        -- left. split; [now left|exact Hallow_other].
        -- left. split; [now right|exact Hallow_other].
        -- right; right; right; right; left. split; [now left|exact Hallow_other].
        -- right; right; right; right; left. split; [now right|exact Hallow_other].
      * (* Nonstandard 3/6-byte SIG access, rejected by the source checks. *)
        eapply (scalar_exact_board_source_raw_fp_ram_low_sig_high_store_access_fault_step);
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists raw, fetch_txns, tlb, ic, fmt.
        repeat (first [assumption | progress split]).
        exists len, second, pa_low, scalar_board_sig_version_write_pa_focused,
          walk_low, walk_high, tlb_mid, tlb_data.
        repeat (first [assumption | progress split]).
        right; left. exact Hodd.
      * (* Byte/halfword PMP denial. *)
        eapply (scalar_exact_board_source_raw_fp_ram_low_sig_high_store_access_fault_step);
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists raw, fetch_txns, tlb, ic, fmt.
        repeat (first [assumption | progress split]).
        exists len, second, pa_low, scalar_board_sig_version_write_pa_focused,
          walk_low, walk_high, tlb_mid, tlb_data.
        repeat (first [assumption | progress split]).
        destruct Hsmall as [Hsmall1|Hsmall2].
        -- right; right; left. split; [now left|exact Hdeny_small].
        -- right; right; left. split; [now right|exact Hdeny_small].
        all: repeat (first [assumption | progress split]); try (intros Hcache; apply Hcache_low; exact Hcache).
      * (* Denied 5/7-byte tail, preserving its actual first denied address. *)
        eapply (scalar_exact_board_source_raw_fp_ram_low_sig_high_store_access_fault_step);
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists raw, fetch_txns, tlb, ic, fmt.
        repeat (first [assumption | progress split]).
        exists len, second, pa_low, scalar_board_sig_version_write_pa_focused,
          walk_low, walk_high, tlb_mid, tlb_data.
        repeat (first [assumption | progress split]).
        right; right; right; right; right. split; [exact Hlarge|exact Hdeny_large].

    + (* CLINT branch *)
      assert (Hclint_range : scalar_clint_window pa_high (Z.of_nat (snd second)))
        by exact Hclint.
      destruct (scalar_first_denied
        (scalar_physical_checks cs eff AccStore pa_high (snd second) pma_mmio_attrs))
        as [fault |] eqn:Hdenied.
      * assert (Hclint_case :
          scalar_exact_board_source_raw_fp_ram_low_clint_high_store_access_fault_case sys h).
        { split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
          exists raw, fetch_txns, tlb, ic, fmt.
          split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|].
          split; [exact Hfunct3|]. split; [exact Halign|]. split; [exact Hactive|].
          exists len, second, pa_low, pa_high, walk_low, walk_high, tlb_mid, tlb_data.
          split; [exact Hplan|]. split; [exact Hlow|].
          split; [exact Hallowed|]. split; [exact Hrange|]. split; [exact Hhigh|].
          split; [exact Hclint_range|]. split; [left; now exists fault|].
          exact (conj Hwalk_low (conj Hwalk_high Hcache_low)). }
        eapply scalar_exact_board_source_raw_fp_ram_low_clint_high_store_access_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | exact Hclint_case | exact Hrun].
      * pose proof Hdenied as Hdenied_eq.
        assert (Hodd : scalar_aligned_odd_range pa_high (snd second) = false).
        { destruct (scalar_aligned_odd_range pa_high (snd second)) eqn:E;
            [|reflexivity].
          pose proof (scalar_clint_aligned_nonstandard_first_denied cs eff pa_high
            (snd second) AccStore ltac:(lia) E) as Hbad.
          congruence. }
        assert (Hpermits : forall j,
          (j < snd second / width_bytes (scalar_uniform_width pa_high (snd second)))%nat ->
          pmp_check (csr_pmp cs) eff
            (bv_add_Z pa_high (Z.of_nat j * width_bytes_Z
              (scalar_uniform_width pa_high (snd second))))
            (scalar_uniform_width pa_high (snd second)) AccStore = true).
        { apply scalar_first_denied_none_all_allowed in Hdenied.
          unfold scalar_physical_checks in Hdenied. rewrite Hodd in Hdenied.
          intros j Hj.
          apply Forall_forall with (x :=
            (bv_add_Z pa_high
              (Z.of_nat (j * width_bytes (scalar_uniform_width pa_high (snd second)))),
             scalar_uniform_width pa_high (snd second),
             pmp_check (csr_pmp cs) eff
               (bv_add_Z pa_high
                 (Z.of_nat (j * width_bytes (scalar_uniform_width pa_high (snd second)))))
               (scalar_uniform_width pa_high (snd second)) AccStore)) in Hdenied.
          - cbn beta iota in Hdenied. now rewrite Nat2Z.inj_mul in Hdenied.
          - apply in_map_iff. exists j. split; [reflexivity|]. apply in_seq. lia. }
        destruct (classic (ScalarAccessBoardExactPmaClintAlignedRejectedDecoder.scalar_clint_native_register_rejected pa_high
          (scalar_uniform_width pa_high (snd second)))) as [Hreject | Haccept].
        { assert (Hclint_case :
            scalar_exact_board_source_raw_fp_ram_low_clint_high_store_access_fault_case sys h).
          { split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
            exists raw, fetch_txns, tlb, ic, fmt.
            split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|].
            split; [exact Hfunct3|]. split; [exact Halign|]. split; [exact Hactive|].
            exists len, second, pa_low, pa_high, walk_low, walk_high, tlb_mid, tlb_data.
            split; [exact Hplan|]. split; [exact Hlow|].
            split; [exact Hallowed|]. split; [exact Hrange|]. split; [exact Hhigh|].
            split; [exact Hclint_range|].
            split; [right; exact (conj Hdenied_eq (conj Hodd (conj Hreject Hpermits)))|].
            exact (conj Hwalk_low (conj Hwalk_high Hcache_low)). }
          eapply scalar_exact_board_source_raw_fp_ram_low_clint_high_store_access_fault_step;
            [exact Hmachine | exact Hexit | exact Htick | exact Hclint_case | exact Hrun]. }
        { destruct (scalar_clint_translated_accepted_second_range cfg cs priv
            AccStore tlb_mid va w len second walk_high pa_high tlb_data
            Hplan Hhigh Hclint_range Haccept)
            as (Hw8 & Hlen4 & Hsecond4 & Haccepted).
          pose proof Haccept as Hnative_ok.
          assert (Hfmt64 : fmt = Fp64).
          { destruct fmt; cbv [w scalar_fp_access_width] in Hw8; congruence. }
          subst fmt.
          change (snd second = 4%nat) in Hsecond4.
          assert (Hchunk : scalar_uniform_width pa_high 4 = W4).
          { unfold scalar_uniform_width.
            destruct Haccepted as [Hmsip | Htimer]; [rewrite Hmsip | rewrite Htimer];
              vm_compute; reflexivity. }
          assert (Hclint_range4 : scalar_clint_window pa_high 4).
          { rewrite Hsecond4 in Hclint_range. exact Hclint_range. }
          assert (Haccept4 : ~ ScalarAccessBoardExactPmaClintAlignedRejectedDecoder.scalar_clint_native_register_rejected pa_high W4).
          { change (~ ScalarAccessBoardExactPmaClintAlignedRejectedDecoder.scalar_clint_native_register_rejected pa_high
              (scalar_uniform_width pa_high (snd second))) in Hnative_ok.
            rewrite Hsecond4, Hchunk in Hnative_ok. exact Hnative_ok. }
          assert (Hpmp_high : pmp_check (csr_pmp cs) eff pa_high W4 AccStore = true).
          { pose proof (Hpermits 0%nat) as Hp.
            assert (Hj : (0 < snd second / width_bytes (scalar_uniform_width pa_high (snd second)))%nat).
            { replace (snd second) with 4%nat by (symmetry; exact Hsecond4).
              rewrite Hchunk. cbn [width_bytes]. lia. }
            specialize (Hp Hj).
            replace (snd second) with 4%nat in Hp by (symmetry; exact Hsecond4).
            rewrite Hchunk in Hp. cbn [width_bytes_Z] in Hp.
            rewrite bv_add_Z_0 in Hp. exact Hp. }
          subst len.
          change (translate_addr_direct cfg cs tlb priv AccStore va walk_low
            (TransOk pa_low tlb_mid)) in Hlow.
          change (translate_addr_direct cfg cs tlb_mid priv AccStore (fst second)
            walk_high (TransOk pa_high tlb_data)) in Hhigh.
          change (bus_txns_step ram_bus walk_high ram_after ram_after) in Hwalk_high.
          unfold w in Hplan. cbn [scalar_fp_access_width] in Hplan.
          assert (Hclint_case:
            scalar_exact_board_source_raw_fp_ram_low_clint_high_store_success_case sys h).
          { split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
            exists raw, fetch_txns, tlb, ic, second, pa_low, pa_high,
              walk_low, walk_high, tlb_mid, tlb_data.
            split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|].
            split; [exact Hfunct3|]. split; [exact Halign|]. split; [exact Hactive|].
            split; [exact Hplan|]. split; [exact Hlow|]. split; [exact Hallowed|].
            split; [exact Hrange|]. split; [exact Hhigh|]. split; [exact Hclint_range4|].
            split; [exact Haccept4|]. split; [exact Hpmp_high|].
            split; [exact Hwalk_low|]. split; [exact Hwalk_high|]. exact Hcache_low. }
          eapply scalar_exact_board_source_raw_fp_ram_low_clint_high_store_success_step;
            [exact Hmachine | exact Hexit | exact Hfixed_tick | exact Hclint_case | exact Hrun]. }
    + assert (Hrange_high : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board)
          pa_high (snd second) = true).
      { unfold sail_physical_byte_range. apply bool_decide_true. exact Hram. }
      destruct (scalar_first_denied
        (scalar_physical_checks cs eff AccStore pa_high (snd second) pma_ram_attrs))
        as [fault |] eqn:Hallow_high.
      * eapply scalar_exact_board_source_raw_fp_ram_low_high_store_protection_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        apply Hprotect. right. exists fault. exact (conj Hrange_high eq_refl).
      * eapply scalar_exact_board_source_raw_fp_ram_ram_store_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
        exists raw, fetch_txns, tlb, ic, fmt, (Z.of_nat len), pa_low, pa_high,
          walk_low, walk_high, tlb_mid, tlb_data.
        split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|].
        split; [exact Hfunct3|]. split; [exact Halign|]. split; [exact Hfirst|].
        split; [exact Hfirst_page|]. split; [exact Hactive|]. split; [exact Hlow|].
        split; [exact Hwalk_low|].
        rewrite Nat2Z.id.
        split; [exact Hallowed|]. split; [exact Hrange|].
        pose proof (Hcache_high walk_high pa_high tlb_data Hhigh Hrange_high Hallow_high) as Hcache.
        change (translate_addr_direct cfg cs tlb_mid priv AccStore (fst second)
          walk_high (TransOk pa_high tlb_data)) in Hhigh.
        rewrite Hsecondva in Hhigh.
        rewrite Hsecondlength in Hallow_high, Hrange_high.
        exact (conj Hhigh (conj Hwalk_high (conj Hallow_high (conj Hrange_high Hcache)))).
  - eapply scalar_exact_board_source_raw_fp_ram_low_high_translation_fault_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists raw, fetch_txns, tlb, ic, fmt, (Z.of_nat len), pa_low, tlb_mid, exc, walk_low, walk_high.
    split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hopcode|].
    split; [exact Hfunct3|]. split; [exact Halign|]. split; [exact Hactive|].
    split; [exact Hfirst|]. split; [exact Hfirst_page|]. split; [exact Hlow|].
    rewrite Nat2Z.id.
    change (translate_addr_direct cfg cs tlb_mid priv AccStore (fst second)
      walk_high (TransFault exc)) in Hhigh.
    rewrite Hsecondva in Hhigh.
    exact (conj Hallowed (conj Hrange (conj Hhigh (conj Hwalk_low (conj Hwalk_high Hcache_low))))).
Qed.
