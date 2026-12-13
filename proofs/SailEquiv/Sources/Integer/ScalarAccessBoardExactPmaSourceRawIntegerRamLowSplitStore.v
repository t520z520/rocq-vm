(** * Dispatch the second page of an integer store after committing low RAM. *)
From Stdlib Require Import Classical_Prop List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions decidable gmap.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  ICacheBoundary ScalarAccessGeometry MemComposition
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardMachinePmmFramedChain
  SailMacroOutcome ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessSourceTranslationTotal
  ScalarAccessBoardExactPmaSourceRawIntegerSplitRamStoreSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowHighTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowHighPmaFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowHighPmpFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowSigHighStoreSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowClintHighStoreSuccessSchedule
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowClintHighStoreAccessFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowSigHighStoreAccessFaultSchedule
  ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaTranslatedHighStoreRangePmaCases
  ScalarAccessBoardExactPmaTranslatedHighSigStoreDispatchGeometry
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondRange
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreRangeNonstandard
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry
  RunnerScalarWriteRangesSound.

Import ListNotations.
Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_raw_integer_ram_high_route cs tlb_mid priv va w first
    ram_after (pa_low : paddr) (high_bytes : list (bv 8)) (ic : ICacheState) : Prop :=
  let eff := effective_priv cs priv AccStore in
  let second := width_bytes_Z w - first in
  forall pa walk tlb_data,
  translate_addr_direct cfg cs tlb_mid priv AccStore (@add_vec_int 64 va first) walk
    (TransOk pa tlb_data) ->
  bus_txns_step ram_bus walk ram_after ram_after ->
  pma_check_range cfg pa second AccStore false false = None \/
  (sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (Z.to_nat second) = true /\
   (scalar_first_denied
      (scalar_physical_checks cs eff AccStore pa (Z.to_nat second) pma_ram_attrs) = None ->
    icache_byte_matches_ram (mem_write_bytes ram_after pa high_bytes) ic)) \/
    (w = W8 /\ first = 4 /\
     pmp_check (csr_pmp cs) eff pa W4 AccStore = true /\
     (range_contains sail_sig_base sail_sig_size pa W4 = true \/
      (scalar_clint_window pa 4 /\ ~ scalar_clint_native_register_rejected pa W4)) /\
     forall addr b, ic !! addr = Some b ->
       bv_unsigned addr < bv_unsigned pa_low \/ bv_unsigned pa_low + 4 <= bv_unsigned addr) \/
    (scalar_clint_window pa (Z.of_nat (Z.to_nat second)) /\
     ((exists fault, scalar_first_denied
        (scalar_physical_checks cs eff AccStore pa (Z.to_nat second) pma_mmio_attrs) = Some fault) \/
      (let len := Z.to_nat second in
       let chunk := scalar_uniform_width pa len in
       scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_mmio_attrs) = None /\
       scalar_aligned_odd_range pa len = false /\
       scalar_clint_native_register_rejected pa chunk /\
       forall j, (j < len / width_bytes chunk)%nat ->
         pmp_check (csr_pmp cs) eff
           (bv_add_Z pa (Z.of_nat j * width_bytes_Z chunk)) chunk AccStore = true))) \/
    (pa = scalar_board_sig_version_write_pa_focused /\
     let len := Z.to_nat second in
     let decision := scalar_first_denied
       (scalar_physical_checks cs eff AccStore pa len pma_mmio_attrs) in
     (((len = 1%nat \/ len = 2%nat) /\ decision = None) \/
      (len = 3%nat \/ len = 6%nat) \/
      ((len = 1%nat \/ len = 2%nat) /\ decision = Some pa) \/
      (len = 4%nat /\ pmp_check (csr_pmp cs) eff pa W4 AccStore = false) \/
      ((len = 5%nat \/ len = 7%nat) /\ decision = None) \/
      ((len = 5%nat \/ len = 7%nat) /\ exists fault, decision = Some fault))).

Definition scalar_exact_board_source_raw_integer_ram_low_split_store_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists raw fetch_txns tlb ic w first pa_low tlb_mid walk_low,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    let rs := bv_extract 15 5 raw in
    let src := bv_extract 20 5 raw in
    let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
    raw = encode_store w imm rs src /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccStore in
    let bytes := word_to_le_bytes w (read_xreg h src) in
    let ram_after := mem_write_bytes (sys_ram sys) pa_low (firstn (Z.to_nat first) bytes) in
    is_aligned va w = false /\
    translation_active cs eff = true /\
    0 < first < width_bytes_Z w /\
    first = scalar_first_page_bytes (bv_unsigned va) (width_bytes_Z w) /\
    translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low tlb_mid) /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    scalar_first_denied
      (scalar_physical_checks cs eff AccStore pa_low (Z.to_nat first) pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low (Z.to_nat first) = true /\
    (icache_byte_matches_ram (sys_ram sys) ic -> icache_byte_matches_ram ram_after ic) /\
    scalar_exact_board_raw_integer_ram_high_route cs tlb_mid priv va w first ram_after pa_low
      (skipn (Z.to_nat first) bytes) ic.

Definition scalar_exact_board_source_raw_integer_ram_low_split_store_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_integer_ram_low_split_store_case sys h.

Theorem scalar_exact_board_source_raw_integer_ram_low_split_store_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_ram_low_split_store_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros Hmachine Hexit Htick
    (Hwait & Hnone & raw & fetch_txns & tlb & ic & w & first & pa_low & tlb_mid & walk_low &
     Hfetch & Hbus & Hopcode & Halign & Hactive & Hfirst & Hpage & Hlow & Hwalk_low &
     Hallow_low & Hrange_low & Hcache & Hroute) Hrun.
  set (rs := bv_extract 15 5 raw) in *.
  set (src := bv_extract 20 5 raw) in *.
  set (imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)) in *.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (eff := effective_priv cs priv AccStore) in *.
  set (ram_after := mem_write_bytes (sys_ram sys) pa_low
    (firstn (Z.to_nat first) (word_to_le_bytes w (read_xreg h src)))) in *.
  set (high_bytes := skipn (Z.to_nat first) (word_to_le_bytes w (read_xreg h src))) in *.
  unfold scalar_exact_board_raw_integer_ram_high_route in Hroute.
  cbv zeta in Hroute. fold eff in Hroute.
  destruct (scalar_sail_board_direct_translation_total 0x80000000 0 cs tlb_mid priv
    AccStore (@add_vec_int 64 va first) ram_after ltac:(split; [reflexivity | apply Z.le_refl]))
    as (walk_high & result & Hhigh & Hwalk_high & _).
  set (split_second := (@add_vec_int 64 va first, Z.to_nat (width_bytes_Z w - first))).
  assert (Hsplit_plan : scalar_virtual_ranges true va w = [(va, Z.to_nat first); split_second]).
  { assert (Hroom : 4096 - bv_unsigned va `mod` 4096 = first).
    { unfold scalar_first_page_bytes in Hpage. lia. }
    unfold scalar_virtual_ranges. cbn [andb].
    change (Z.of_nat (width_bytes w)) with (width_bytes_Z w).
    rewrite Hroom.
    assert (Hsplit : (first <? width_bytes_Z w) = true) by (apply Z.ltb_lt; lia).
    rewrite Hsplit.
    unfold split_second. rewrite (sail_scalar_address_offset va first).
    rewrite Z2Nat.inj_sub by lia.
    unfold width_bytes_Z. now rewrite Nat2Z.id. }
  destruct result as [pa_high tlb_data | exc].
  - destruct (Hroute pa_high walk_high tlb_data Hhigh Hwalk_high)
      as [Hpma | [(Hrange_high & Hpost_cache) |
        [(Hw & Hfirst4 & Hallow_high & Hdevice & Hlow_cache) | [(Hwindow & Hfault) | (Hsig_pa & Hsig_fault)]]]].
    + eapply scalar_exact_board_source_raw_integer_ram_low_high_pma_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, first, pa_low, tlb_mid, pa_high, tlb_data,
        walk_low, walk_high.
      repeat (first [assumption | progress split]).
    + destruct (scalar_first_denied (scalar_physical_checks cs eff AccStore pa_high
        (Z.to_nat (width_bytes_Z w - first)) pma_ram_attrs)) as [fault |] eqn:Hallow_high.
      * eapply scalar_exact_board_source_raw_integer_ram_low_high_pmp_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|].
        exists raw, fetch_txns, tlb, ic, w, first, pa_low, tlb_mid, pa_high, tlb_data, fault,
          walk_low, walk_high.
        repeat (first [assumption | progress split]).
      * eapply scalar_exact_board_source_raw_integer_split_ram_store_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|].
        exists raw, fetch_txns, tlb, ic, w, first, pa_low, tlb_mid, walk_low, pa_high, tlb_data,
          walk_high.
        pose proof (Hpost_cache eq_refl) as Hcache_final.
        repeat (first [assumption | progress split]).
    + subst w. rewrite Hfirst4 in Hpage. subst first.
      set (second := (@add_vec_int 64 va 4, 4%nat)).
      assert (Hplan : scalar_virtual_ranges true va W8 = [(va, 4%nat); second]).
      { change (4 = Z.min 8 (4096 - bv_unsigned va `mod` 4096)) in Hpage.
        assert (Hroom : 4096 - bv_unsigned va `mod` 4096 = 4) by lia.
        unfold scalar_virtual_ranges. cbn [andb]. rewrite Hroom.
        unfold second. rewrite (sail_scalar_address_offset va 4). reflexivity. }
      change (translate_addr_direct cfg cs tlb_mid priv AccStore (fst second) walk_high
        (TransOk pa_high tlb_data)) in Hhigh.
      destruct Hdevice as [Hsig | (Hwindow & Haccept)].
      * eapply scalar_exact_board_source_raw_integer_ram_low_sig_high_store_success_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|].
        exists raw, fetch_txns, tlb, ic, second, pa_low, pa_high, walk_low, walk_high, tlb_mid, tlb_data.
        repeat (first [assumption | progress split]).
      * eapply scalar_exact_board_source_raw_integer_ram_low_clint_high_store_success_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|].
        exists raw, fetch_txns, tlb, ic, second, pa_low, pa_high, walk_low, walk_high, tlb_mid, tlb_data.
        repeat (first [assumption | progress split]).
    + eapply scalar_exact_board_source_raw_integer_ram_low_clint_high_store_access_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w.
      refine (conj Hfetch (conj Hbus (conj Hopcode (conj Halign (conj Hactive _))))).
      exists (Z.to_nat first), split_second, pa_low, pa_high, walk_low, walk_high, tlb_mid, tlb_data.
      exact (conj Hsplit_plan (conj Hlow (conj Hallow_low (conj Hrange_low (conj Hhigh
        (conj Hwindow (conj Hfault (conj Hwalk_low (conj Hwalk_high Hcache))))))))).
    + eapply scalar_exact_board_source_raw_integer_ram_low_sig_high_store_access_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w.
      refine (conj Hfetch (conj Hbus (conj Hopcode (conj Halign (conj Hactive _))))).
      exists (Z.to_nat first), split_second, pa_low, pa_high, walk_low, walk_high, tlb_mid, tlb_data.
      exact (conj Hsplit_plan (conj Hlow (conj Hallow_low (conj Hrange_low (conj Hhigh
        (conj Hsig_pa (conj Hsig_fault (conj Hwalk_low (conj Hwalk_high Hcache))))))))).
  - eapply scalar_exact_board_source_raw_integer_ram_low_high_translation_fault_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    split; [exact Hwait|]. split; [exact Hnone|].
    exists raw, fetch_txns, tlb, ic, w, first, pa_low, tlb_mid, exc, walk_low, walk_high.
    repeat (first [assumption | progress split]).
Qed.

Theorem scalar_exact_board_source_raw_integer_ram_low_split_store_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_integer_ram_low_split_store_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_raw_integer_ram_low_split_store_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) Hrun).
Qed.

Definition scalar_exact_board_raw_integer_ram_high_cache cs tlb_mid priv va w first
    ram_after (pa_low : paddr) (high_bytes : list (bv 8)) (ic : ICacheState) : Prop :=
  let eff := effective_priv cs priv AccStore in
  let size := width_bytes_Z w - first in
  forall pa walk tlb_data,
    translate_addr_direct cfg cs tlb_mid priv AccStore (@add_vec_int 64 va first) walk
      (TransOk pa tlb_data) ->
    bus_txns_step ram_bus walk ram_after ram_after ->
    (sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (Z.to_nat size) = true ->
     scalar_first_denied
       (scalar_physical_checks cs eff AccStore pa (Z.to_nat size) pma_ram_attrs) = None ->
     icache_byte_matches_ram (mem_write_bytes ram_after pa high_bytes) ic) /\
    (w = W8 -> first = 4 ->
     pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
     (range_contains sail_sig_base sail_sig_size pa W4 = true \/
      (scalar_clint_window pa 4 /\ ~ scalar_clint_native_register_rejected pa W4)) ->
     forall addr b, ic !! addr = Some b ->
       bv_unsigned addr < bv_unsigned pa_low \/ bv_unsigned pa_low + 4 <= bv_unsigned addr).

Theorem scalar_exact_board_raw_integer_ram_high_route_from_cache
    cs tlb_mid priv va w first ram_after pa_low high_bytes ic second :
  first = Z.of_nat (Z.to_nat first) ->
  scalar_virtual_ranges true va w = [(va, Z.to_nat first); second] ->
  scalar_exact_board_raw_integer_ram_high_cache cs tlb_mid priv va w first ram_after pa_low high_bytes ic ->
  scalar_exact_board_raw_integer_ram_high_route cs tlb_mid priv va w first ram_after pa_low high_bytes ic.
Proof.
  intros Hfirst_nat Hplan Hcache pa walk tlb_data Htranslate Hbus.
  set (size := width_bytes_Z w - first).
  set (eff := effective_priv cs priv AccStore).
  destruct (Hcache pa walk tlb_data Htranslate Hbus) as (Hram_cache & Hdevice_cache).
  destruct (scalar_paged_two_range_split va w (Z.to_nat first) second Hplan)
    as (Hbounds & _ & Hsecond).
  assert (Hsecond_va : fst second = @add_vec_int 64 va first).
  { rewrite Hsecond. cbn [fst]. now rewrite <- Hfirst_nat. }
  assert (Hlength : size = Z.of_nat (snd second)).
  { rewrite Hsecond. cbn [snd]. unfold size, width_bytes_Z in *.
    rewrite Nat2Z.inj_sub; lia. }
  assert (Hsize : 0 < size < 8).
  { assert (Hwidth : width_bytes_Z w <= 8) by (destruct w; cbv [width_bytes_Z width_bytes]; lia).
    unfold size. lia. }
  change (translate_addr_direct cfg cs tlb_mid priv AccStore
    (@add_vec_int 64 va first) walk (TransOk pa tlb_data)) in Htranslate.
  assert (Htranslate_second : translate_addr_direct cfg cs tlb_mid priv AccStore
    (fst second) walk (TransOk pa tlb_data)).
  { now rewrite Hsecond_va. }
  pose proof (scalar_paged_second_range_page_aligned va w (Z.to_nat first) second Hplan)
    as Hva.
  pose proof (scalar_direct_translation_page_offset cfg cs priv AccStore tlb_mid
    (fst second) walk pa tlb_data Htranslate_second) as Hpa.
  change (bv_unsigned (fst second) mod 4096 = 0) in Hva.
  change (bv_unsigned pa mod 4096 = bv_unsigned (fst second) mod 4096) in Hpa.
  rewrite Hva in Hpa.
  fold size eff in Hram_cache |- *.
  rewrite Hlength, Nat2Z.id in Hram_cache |- *.
  rewrite Hlength in Hsize.
  destruct (scalar_exact_board_page_aligned_high_store_pma_cases pa
    (Z.of_nat (snd second)) (proj1 Hsize) Hpa)
    as [Hpma | [(Hpma & Hsig) | [(Hpma & Hclint) | (Hpma & Hram)]]].
  - now left.
  - subst pa.
    pose proof (scalar_sig_version_store_range_cases cs eff (snd second) ltac:(lia))
      as Hsig_cases.
    unfold scalar_sig_version_store_range_admission in Hsig_cases.
    destruct Hsig_cases as
      [[Hsize4 Hallow] | [[Hsize4 Hdeny] | [[Hother Hallow] |
       [[Hodd Hdeny] | [[Hsmall Hdeny] | [Hlarge Hdeny]]]]]].
    + assert (Hlength4 : width_bytes_Z w - first = 4).
      { unfold size in Hlength. now rewrite Hsize4 in Hlength. }
      assert (Hlarge : 4 < width_bytes_Z w) by lia.
      assert (Hw : w = W8).
      { destruct w; cbv [width_bytes_Z width_bytes] in Hlarge; try lia; reflexivity. }
      assert (Hfirst4 : first = 4).
      { rewrite Hw in Hlength4. change (8 - first = 4) in Hlength4. lia. }
      assert (Hpermit : pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused W4 AccStore = true).
      { rewrite Hsize4 in Hallow.
        change ((if pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused W4 AccStore
            then None else Some scalar_board_sig_version_write_pa_focused) = None) in Hallow.
        destruct (pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused W4 AccStore); congruence. }
      assert (Hrange : range_contains sail_sig_base sail_sig_size scalar_board_sig_version_write_pa_focused W4 = true)
        by (vm_compute; reflexivity).
      right; right; left.
      exact (conj Hw (conj Hfirst4 (conj Hpermit
        (conj (or_introl Hrange) (Hdevice_cache Hw Hfirst4 Hpermit (or_introl Hrange)))))).
    + assert (Hdeny4 : pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused W4 AccStore = false).
      { rewrite Hsize4 in Hdeny.
        change ((if pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused W4 AccStore
            then None else Some scalar_board_sig_version_write_pa_focused) =
            Some scalar_board_sig_version_write_pa_focused) in Hdeny.
        destruct (pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused W4 AccStore); congruence. }
      right; right; right; right. split; [reflexivity|].
      right; right; right; left. exact (conj Hsize4 Hdeny4).
    + right; right; right; right. split; [reflexivity|].
      destruct Hother as [Hone | [Htwo | [Hfive | Hseven]]].
      * left. exact (conj (or_introl Hone) Hallow).
      * left. exact (conj (or_intror Htwo) Hallow).
      * right; right; right; right; left. exact (conj (or_introl Hfive) Hallow).
      * right; right; right; right; left. exact (conj (or_intror Hseven) Hallow).
    + right; right; right; right. split; [reflexivity|].
      right; left. exact Hodd.
    + right; right; right; right. split; [reflexivity|].
      right; right; left. exact (conj Hsmall Hdeny).
    + right; right; right; right. split; [reflexivity|].
      right; right; right; right; right. exact (conj Hlarge Hdeny).
  - destruct (scalar_first_denied
      (scalar_physical_checks cs eff AccStore pa (snd second) pma_mmio_attrs))
      as [fault |] eqn:Hdenied.
    + right; right; right; left. split; [exact Hclint|]. left. now exists fault.
    + assert (Hodd : scalar_aligned_odd_range pa (snd second) = false).
      { destruct (scalar_aligned_odd_range pa (snd second)) eqn:E; [|reflexivity].
        pose proof (scalar_clint_aligned_nonstandard_first_denied cs eff pa
          (snd second) AccStore ltac:(lia) E) as Hbad.
        congruence. }
      set (chunk := scalar_uniform_width pa (snd second)).
      assert (Hpermits : forall j, (j < snd second / width_bytes chunk)%nat ->
        pmp_check (csr_pmp cs) eff (bv_add_Z pa (Z.of_nat j * width_bytes_Z chunk)) chunk AccStore = true).
      { pose proof Hdenied as Hall.
        apply scalar_first_denied_none_all_allowed in Hall.
        unfold scalar_physical_checks in Hall. rewrite Hodd in Hall. fold chunk in Hall.
        intros j Hj.
        apply List.Forall_forall with (x :=
          (bv_add_Z pa (Z.of_nat (j * width_bytes chunk)), chunk,
           pmp_check (csr_pmp cs) eff
             (bv_add_Z pa (Z.of_nat (j * width_bytes chunk))) chunk AccStore)) in Hall.
        - cbn beta iota in Hall. now rewrite Nat2Z.inj_mul in Hall.
        - apply in_map_iff. exists j. split; [reflexivity|]. apply in_seq. lia. }
      destruct (classic (scalar_clint_native_register_rejected pa chunk)) as [Hreject | Haccept].
      * right; right; right; left. split; [exact Hclint|].
        right. exact (conj Hdenied (conj Hodd (conj Hreject Hpermits))).
      * destruct (scalar_clint_translated_accepted_second_range cfg cs priv
          AccStore tlb_mid va w (Z.to_nat first) second walk pa tlb_data
          Hplan Htranslate_second Hclint Haccept)
          as (Hw & Hfirst4_nat & Hsecond4 & Haccepted).
        assert (Hfirst4 : first = 4) by lia.
        assert (Hchunk : scalar_uniform_width pa 4 = W4).
        { unfold scalar_uniform_width.
          destruct Haccepted as [Hmsip | Htimer]; [rewrite Hmsip | rewrite Htimer];
            vm_compute; reflexivity. }
        change (snd second = 4%nat) in Hsecond4.
        unfold chunk in Haccept, Hpermits.
        rewrite Hsecond4, Hchunk in Haccept, Hpermits.
        rewrite Hsecond4 in Hclint.
        assert (Hpmp : pmp_check (csr_pmp cs) eff pa W4 AccStore = true).
        { specialize (Hpermits 0%nat ltac:(cbn; lia)).
          change (pmp_check (csr_pmp cs) eff (bv_add_Z pa 0) W4 AccStore = true) in Hpermits.
          now rewrite bv_add_Z_0 in Hpermits. }
        pose proof (or_intror (conj Hclint Haccept) :
          range_contains sail_sig_base sail_sig_size pa W4 = true \/
          (scalar_clint_window pa 4 /\ ~ scalar_clint_native_register_rejected pa W4)) as Hdevice.
        right; right; left.
        exact (conj Hw (conj Hfirst4 (conj Hpmp
          (conj Hdevice (Hdevice_cache Hw Hfirst4 Hpmp Hdevice))))).
  - right; left.
    assert (Hrange : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (snd second) = true).
    { unfold sail_physical_byte_range. apply bool_decide_true. exact Hram. }
    exact (conj Hrange (fun Hallow => Hram_cache Hrange Hallow)).
Qed.
