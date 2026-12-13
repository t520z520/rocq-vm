(** * Dispatch misaligned STORE through first translation and RAM protection. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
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
  ScalarAccessSourceTranslationDeterminism
  ScalarAccessBoardExactPmaFirstIntegerStoreRouteClassify
  ScalarAccessBoardExactPmaFirstClintW8FragmentClassify
  ScalarAccessBoardExactPmaTranslatedFirstStorePmaCases
  ScalarAccessBoardExactPmaSourceRawIntegerFirstStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerSingletonRamStoreSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowSplitStore
  ScalarAccessBoardExactPmaSourceRawIntegerClintLowStore
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedMisalignedClintSingletonStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedMisalignedClintW8SingletonStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerBareMisalignedClintStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerFirstClintStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerMisalignedSigStoreFaultW2Schedule
  ScalarAccessBoardExactPmaSourceRawIntegerMisalignedSigStoreFaultW4Schedule
  ScalarAccessBoardExactPmaSourceRawIntegerMisalignedSigStoreFaultW8Schedule
  ScalarAccessBoardExactPmaSigStoreDecode ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaSourceRawIntegerSigPlatformSplitStoreFault
  ScalarAccessBoardExactPmaSourceRawIntegerSigPlatformSplitStoreReservedFault
  ScalarAccessBoardExactPmaTranslatedSigMisalignedStoreGeometry
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStore
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessBoardExactPmaKnownSourceFetchMatch
  RunnerScalarWriteRangesSound ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder.
Import ListNotations.
Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_raw_integer_misaligned_store_route sys h tlb (ic : ICacheState) w va src : Prop :=
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  forall pa tlb_data walk first,
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) ->
      bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) ->
      ((translation_active cs eff = true /\ 0 < first < width_bytes_Z w /\
        first = scalar_first_page_bytes (bv_unsigned va) (width_bytes_Z w)) \/
       (first = width_bytes_Z w /\
        scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)])) ->
      pma_check_range cfg pa first AccStore false false = None \/
      (sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (Z.to_nat first) = true /\
       (scalar_first_denied
          (scalar_physical_checks cs eff AccStore pa (Z.to_nat first) pma_ram_attrs) = None ->
        (first = width_bytes_Z w /\
         icache_byte_matches_ram
           (mem_write_bytes (sys_ram sys) pa (word_to_le_bytes w (read_xreg h src))) ic) \/
        (translation_active cs eff = true /\ 0 < first < width_bytes_Z w /\
         first = scalar_first_page_bytes (bv_unsigned va) (width_bytes_Z w) /\
         let bytes := word_to_le_bytes w (read_xreg h src) in
         let ram_after := mem_write_bytes (sys_ram sys) pa (firstn (Z.to_nat first) bytes) in
         (icache_byte_matches_ram (sys_ram sys) ic -> icache_byte_matches_ram ram_after ic) /\
         scalar_exact_board_raw_integer_ram_high_route cs tlb_data priv va w first
           ram_after pa (skipn (Z.to_nat first) bytes) ic))) \/
      (translation_active cs eff = true /\ 0 < first < width_bytes_Z w /\
       first = scalar_first_page_bytes (bv_unsigned va) (width_bytes_Z w) /\
       scalar_clint_window pa (Z.of_nat (Z.to_nat first)) /\
       let chunk := scalar_uniform_width pa (Z.to_nat first) in
      let permit j := pmp_check (csr_pmp cs) eff
        (bv_add_Z pa (Z.of_nat j * width_bytes_Z chunk)) chunk AccStore in
      (scalar_aligned_odd_range pa (Z.to_nat first) = true \/
       (scalar_aligned_odd_range pa (Z.to_nat first) = false /\ exists denied : option nat,
        match denied with
        | Some i => (i < Z.to_nat first / width_bytes chunk)%nat /\
            (forall j, (j < i)%nat -> permit j = true) /\ permit i = false
        | None => (width_bytes chunk <= Z.to_nat first)%nat /\
            scalar_clint_native_register_rejected pa chunk /\
            forall j, (j < Z.to_nat first / width_bytes chunk)%nat -> permit j = true
        end))) \/
      (w = W8 /\ exists second,
       translation_active cs eff = true /\
       scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
       scalar_uniform_width pa 4%nat = W4 /\
       scalar_clint_window pa 4 /\
       ~ scalar_clint_native_register_rejected pa W4 /\
       pmp_check (csr_pmp cs) eff pa W4 AccStore = true /\
       scalar_exact_board_raw_integer_clint_low_high_cache cs priv tlb_data second (sys_ram sys)
         (skipn 4 (word_to_le_bytes W8 (read_xreg h src))) ic) \/
      ((w = W2 \/ w = W4) /\ translation_active cs eff = true /\
       scalar_virtual_ranges true va w = [(va, width_bytes w)] /\
       scalar_clint_window pa (width_bytes_Z w)) \/
      (w = W8 /\ translation_active cs eff = true /\
       scalar_virtual_ranges true va W8 = [(va, 8%nat)] /\
       scalar_clint_window pa 8) \/
      (translation_active cs eff = false /\ scalar_clint_window pa (width_bytes_Z w)) \/
      (w = W2 /\ range_contains sail_sig_base sail_sig_size pa W2 = true) \/
      (w = W4 /\ range_contains sail_sig_base sail_sig_size pa W4 = true) \/
      (w = W8 /\ range_contains sail_sig_base sail_sig_size pa W8 = true).


Definition scalar_exact_board_raw_integer_misaligned_store_cache sys h tlb
    (ic : ICacheState) w va src : Prop :=
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  forall pa tlb_data walk first,
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) ->
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) ->
    (sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (Z.to_nat first) = true ->
     scalar_first_denied
       (scalar_physical_checks cs eff AccStore pa (Z.to_nat first) pma_ram_attrs) = None ->
     (first = width_bytes_Z w ->
       icache_byte_matches_ram
         (mem_write_bytes (sys_ram sys) pa (word_to_le_bytes w (read_xreg h src))) ic) /\
     (translation_active cs eff = true -> 0 < first < width_bytes_Z w ->
       first = scalar_first_page_bytes (bv_unsigned va) (width_bytes_Z w) ->
       let bytes := word_to_le_bytes w (read_xreg h src) in
       let ram_after := mem_write_bytes (sys_ram sys) pa (firstn (Z.to_nat first) bytes) in
       (icache_byte_matches_ram (sys_ram sys) ic -> icache_byte_matches_ram ram_after ic) /\
       scalar_exact_board_raw_integer_ram_high_cache cs tlb_data priv va w first ram_after pa
         (skipn (Z.to_nat first) bytes) ic)) /\
    (w = W8 -> forall second,
       translation_active cs eff = true ->
       scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
       scalar_uniform_width pa 4%nat = W4 ->
       scalar_clint_window pa 4 ->
       ~ scalar_clint_native_register_rejected pa W4 ->
       pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
       scalar_exact_board_raw_integer_clint_low_high_cache cs priv tlb_data second (sys_ram sys)
         (skipn 4 (word_to_le_bytes W8 (read_xreg h src))) ic).

Local Lemma scalar_integer_store_split_ranges va w first :
  0 < first < width_bytes_Z w ->
  first = scalar_first_page_bytes (bv_unsigned va) (width_bytes_Z w) ->
  scalar_virtual_ranges true va w =
    [(va, Z.to_nat first); (@add_vec_int 64 va first, Z.to_nat (width_bytes_Z w - first))].
Proof.
  intros Hsize Hpage.
  assert (Hroom : 4096 - bv_unsigned va `mod` 4096 = first).
  { unfold scalar_first_page_bytes in Hpage. lia. }
  unfold scalar_virtual_ranges. cbn [andb].
  change (Z.of_nat (width_bytes w)) with (width_bytes_Z w).
  rewrite Hroom.
  assert (Hsplit : (first <? width_bytes_Z w) = true) by (apply Z.ltb_lt; lia).
  rewrite Hsplit, (sail_scalar_address_offset va first).
  rewrite Z2Nat.inj_sub by lia.
  unfold width_bytes_Z. now rewrite Nat2Z.id.
Qed.

Theorem scalar_exact_board_raw_integer_misaligned_store_route_from_cache sys h tlb ic w va src :
  is_aligned va w = false ->
  scalar_exact_board_raw_integer_misaligned_store_cache sys h tlb ic w va src ->
  scalar_exact_board_raw_integer_misaligned_store_route sys h tlb ic w va src.
Proof.
  intros Halign Hcache pa tlb_data walk first Hwalk Hbus Hplan.
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccStore).
  destruct (Hcache pa tlb_data walk first Hwalk Hbus) as (Hramcache & Hclintcache).
  assert (Hnot1 : w <> W1).
  { intros ->. unfold is_aligned in Halign.
    assert (H : bool_decide (bv_unsigned va mod 1 = 0) = true)
      by (apply bool_decide_true; apply Z.mod_1_r).
    change (bool_decide (bv_unsigned va mod 1 = 0) = false) in Halign.
    congruence. }
  assert (Hwidths : w = W2 \/ w = W4 \/ w = W8) by (destruct w; intuition).
  assert (Hfirst : 0 < first <= width_bytes_Z w).
  { destruct Hplan as [(_ & Hsize & _) | (-> & _)]; [lia|].
    destruct w; cbv [width_bytes_Z width_bytes]; lia. }
  assert (Hnat : Z.of_nat (Z.to_nat first) = first) by (apply Z2Nat.id; lia).
  pose proof (scalar_exact_board_first_integer_store_route_classify cs eff pa
    (Z.to_nat first) w ltac:(unfold width_bytes_Z in Hfirst; lia)) as Hroute.
  destruct Hroute as [Hpma | fault Hpma Hlo Hhi Hdenied | Hpma Hlo Hhi Hallowed |
    Hpma Hwindow Hsplit Hclint | Hwhole Hpma Hwindow | Hpma Hlo Hhi].
  - left. now rewrite <- Hnat at 1.
  - right; left.
    assert (Hrange : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (Z.to_nat first) = true).
    { unfold sail_physical_byte_range. apply bool_decide_true. exact (conj Hlo Hhi). }
    split; [exact Hrange|]. intros Hnone. congruence.
  - right; left.
    assert (Hrange : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (Z.to_nat first) = true).
    { unfold sail_physical_byte_range. apply bool_decide_true. exact (conj Hlo Hhi). }
    split; [exact Hrange|]. intros _.
    destruct (Hramcache Hrange Hallowed) as (Hsingle & Hsplit).
    destruct Hplan as [(Hactive & Hsize & Hpage) | (Hwhole & Hgeometry)].
    + right. refine (conj Hactive (conj Hsize (conj Hpage _))).
      destruct (Hsplit Hactive Hsize Hpage) as (Hlowcache & Hhighcache).
      split; [exact Hlowcache|].
      eapply scalar_exact_board_raw_integer_ram_high_route_from_cache;
        [symmetry; exact Hnat | apply scalar_integer_store_split_ranges; assumption | exact Hhighcache].
    + left. exact (conj Hwhole (Hsingle Hwhole)).
  - destruct Hplan as [(Hactive & Hsize & Hpage) | (Hwhole & Hgeometry)].
    2: { unfold width_bytes_Z in Hwhole. lia. }
    destruct Hclint as [(Hfour & Hchunk & Hallow & Haccept) | Hreject].
    + assert (Hw : w = W8) by (destruct w; cbn [width_bytes] in Hsplit; try lia; reflexivity).
      assert (Hfirst4 : first = 4) by lia.
      pose proof (scalar_integer_store_split_ranges va w first Hsize Hpage) as Hgeometry.
      rewrite Hw, Hfirst4 in Hgeometry.
      rewrite Hfour in Hchunk, Hwindow.
      right; right; right; left. split; [exact Hw|].
      eexists. refine (conj Hactive (conj Hgeometry (conj Hchunk
        (conj Hwindow (conj Haccept (conj Hallow _)))))).
      eapply Hclintcache; eassumption.
    + right; right; left.
      exact (conj Hactive (conj Hsize (conj Hpage (conj Hwindow Hreject)))).
  - assert (HwholeZ : first = width_bytes_Z w) by (unfold width_bytes_Z; lia).
    rewrite Hwhole in Hwindow.
    destruct Hplan as [(_ & Hsize & _) | (_ & Hgeometry)]; [lia|].
    change (scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)]) in Hgeometry.
    destruct (translation_active cs eff) eqn:Hactive.
    + destruct Hwidths as [Hw | [Hw | Hw]].
      * right; right; right; right; left.
        exact (conj (or_introl Hw) (conj eq_refl (conj Hgeometry Hwindow))).
      * right; right; right; right; left.
        exact (conj (or_intror Hw) (conj eq_refl (conj Hgeometry Hwindow))).
      * subst w. right; right; right; right; right; left.
        exact (conj eq_refl (conj eq_refl (conj Hgeometry Hwindow))).
    + right; right; right; right; right; right; left.
      exact (conj eq_refl Hwindow).
  - destruct Hplan as [(Hactive & Hsize & Hpage) | (Hwhole & Hgeometry)].
    + exfalso.
      pose proof (scalar_integer_store_split_ranges va w first Hsize Hpage) as Hsplit.
      change (pma_check_range cfg pa (Z.of_nat (Z.to_nat first)) AccStore false false =
        Some pma_mmio_attrs) in Hpma.
      destruct (scalar_exact_board_translated_first_store_pma_cases
        cs priv tlb va w (Z.to_nat first) _ walk pa tlb_data Hsplit Hwalk)
        as [Hnone | [(Hdevice & Hwindow) | (Hram & Hram_lo & Hram_hi)]].
      * change (pma_check_range cfg pa (Z.of_nat (Z.to_nat first)) AccStore false false =
          None) in Hnone. congruence.
      * destruct Hwindow as [Hclint_lo Hclint_hi].
        cbv [sail_sig_base sail_sig_size] in Hlo, Hhi. lia.
      * cbv [sail_sig_base sail_sig_size] in Hlo, Hhi. lia.
    + assert (Hrange : range_contains sail_sig_base sail_sig_size pa w = true).
      { unfold range_contains. apply bool_decide_true.
        rewrite Hnat in Hhi. rewrite Hwhole in Hhi. exact (conj Hlo Hhi). }
      right; right; right; right; right; right; right.
      exact (scalar_exact_board_integer_sig_store_width_classify pa w Hwidths Hrange).
Qed.

Definition scalar_exact_board_source_raw_integer_misaligned_ram_store_dispatch_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists raw fetch_txns tlb ic w,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    let rs := bv_extract 15 5 raw in
    let src := bv_extract 20 5 raw in
    let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
    raw = encode_store w imm rs src /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    is_aligned va w = false /\
    scalar_exact_board_raw_integer_misaligned_store_route sys h tlb ic w va src.

Definition scalar_exact_board_source_raw_integer_misaligned_ram_store_dispatch_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_integer_misaligned_ram_store_dispatch_case sys h.

Theorem scalar_exact_board_source_raw_integer_misaligned_ram_store_dispatch_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_misaligned_ram_store_dispatch_case sys h ->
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
    (Hwait & Hnone & raw & fetch_txns & tlb & ic & w & Hfetch & Hbus &
     Hopcode & Halign & Hroute) Hrun.
  unfold scalar_exact_board_raw_integer_misaligned_store_route in Hroute.
  cbv zeta in Hroute.
  set (rs := bv_extract 15 5 raw) in *.
  set (src := bv_extract 20 5 raw) in *.
  set (imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)) in *.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (eff := effective_priv cs priv AccStore) in *.
  destruct (scalar_sail_board_direct_translation_total 0x80000000 0 cs tlb priv
    AccStore va (sys_ram sys) ltac:(split; [reflexivity | apply Z.le_refl]))
    as (walk & result & Hwalk & Hwalk_bus & _).
  set (paged := translation_active cs eff) in *.
  assert (Hplan : exists first,
    (paged = true /\ 0 < first < width_bytes_Z w /\
     first = scalar_first_page_bytes (bv_unsigned va) (width_bytes_Z w)) \/
    (first = width_bytes_Z w /\ scalar_virtual_ranges paged va w = [(va, width_bytes w)])).
  { unfold scalar_virtual_ranges.
    destruct paged eqn:Hpaged; cbn [andb].
    - set (room := 4096 - bv_unsigned va `mod` 4096).
      destruct (room <? Z.of_nat (width_bytes w)) eqn:Hspill.
      + exists room. left. split; [reflexivity|].
        apply Z.ltb_lt in Hspill.
        change (room < width_bytes_Z w) in Hspill.
        assert (Hpos : 0 < room).
        { unfold room. pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)). lia. }
        split; [lia|].
        unfold scalar_first_page_bytes. fold room. rewrite Z.min_r by lia. reflexivity.
      + exists (width_bytes_Z w). right. exact (conj eq_refl eq_refl).
    - exists (width_bytes_Z w). right. exact (conj eq_refl eq_refl). }
  destruct Hplan as (first & Hplan).
  assert (Hfault :
    ((paged = true /\
      exists exc, translate_addr_direct cfg cs tlb priv AccStore va walk (TransFault exc)) \/
     (exists pa tlb_data,
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) /\
      (pma_check_range cfg pa first AccStore false false = None \/
       (sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (Z.to_nat first) = true /\
        exists fault, scalar_first_denied
          (scalar_physical_checks cs eff AccStore pa (Z.to_nat first) pma_ram_attrs) = Some fault)))) ->
    scalar_exact_board_source_raw_integer_first_store_fault_case sys h).
  { intro Hwhy.
    split; [exact Hwait|]. split; [exact Hnone|].
    exists raw, fetch_txns, tlb, ic, w, first, walk.
    split; [exact Hfetch|]. split; [exact Hbus|]. split; [exact Hopcode|].
    split; [right; exact (conj Halign Hplan)|]. split; [exact Hwalk_bus|].
    destruct Hwhy as [Htranslation | (pa & tlb_data & Htranslate & Hprotect)].
    - now left.
    - right. exists pa, tlb_data. exact (conj Htranslate (or_intror (conj Halign Hprotect))). }
  destruct result as [pa tlb_data | exc].
  - destruct (Hroute pa tlb_data walk first Hwalk Hwalk_bus Hplan)
      as [Hpma | [(Hrange & Hram) | [(Hactive & Hsize & Hpage & Hwindow & Hclint) |
         [(Hw & second & Hclint_success) | [(Hw & Hactive & Hgeometry & Hwindow) | [(Hw & Hactive & Hgeometry & Hwindow) | [(Hbare & Hwindow) | [(Hw & Hsig) | [(Hw & Hsig) | (Hw & Hsig)]]]]]]]]].
    + eapply scalar_exact_board_source_raw_integer_first_store_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      apply Hfault. right. exists pa, tlb_data. exact (conj Hwalk (or_introl Hpma)).
    + destruct (scalar_first_denied (scalar_physical_checks cs eff AccStore pa
        (Z.to_nat first) pma_ram_attrs)) as [fault |] eqn:Hdeny.
      * eapply scalar_exact_board_source_raw_integer_first_store_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        apply Hfault. right. exists pa, tlb_data.
        exact (conj Hwalk (or_intror (conj Hrange (ex_intro _ fault Hdeny)))).
      * destruct (Hram eq_refl) as [(Hsingle_width & Hcache) | (Hactive & Hsize & Hpage & Hcache & Hhigh)].
        -- assert (Hsingleton : scalar_virtual_ranges paged va w = [(va, width_bytes w)]).
           { destruct Hplan as [(_ & Hsize & _) | (_ & Hsingle)]; [lia | exact Hsingle]. }
           rewrite Hsingle_width in Hdeny, Hrange.
           unfold width_bytes_Z in Hdeny, Hrange. rewrite Nat2Z.id in Hdeny, Hrange.
           eapply scalar_exact_board_source_raw_integer_singleton_ram_store_step;
             [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
           split; [exact Hwait|]. split; [exact Hnone|].
           exists raw, fetch_txns, tlb, ic, w, pa, tlb_data, walk.
           repeat (first [assumption | progress split]).
        -- eapply scalar_exact_board_source_raw_integer_ram_low_split_store_step;
             [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
           split; [exact Hwait|]. split; [exact Hnone|].
           exists raw, fetch_txns, tlb, ic, w, first, pa, tlb_data, walk.
           repeat (first [assumption | progress split]).
    + set (second := (@add_vec_int 64 va first, Z.to_nat (width_bytes_Z w - first))).
      assert (Hsplit_ranges : scalar_virtual_ranges true va w = [(va, Z.to_nat first); second]).
      { apply scalar_integer_store_split_ranges; assumption. }
      eapply scalar_exact_board_source_raw_integer_first_clint_store_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, (Z.to_nat first), second, pa, walk, tlb_data.
      exact (conj Hfetch (conj Hbus (conj Hopcode (conj Halign (conj Hactive
        (conj Hsplit_ranges (conj Hwalk (conj Hwalk_bus (conj Hwindow Hclint))))))))).
    + subst w.
      eapply scalar_exact_board_source_raw_integer_clint_low_store_source_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, pa, second, walk, tlb_data.
      destruct Hclint_success as (Hactive & Hgeometry & Hwidth & Hwindow & Haccept & Hallow & Hcache).
      split; [exact Hfetch|]. split; [exact Hbus|]. split; [exact Hopcode|].
      split; [exact Halign|]. split; [exact Hactive|]. split; [exact Hgeometry|].
      split; [exact Hwalk|]. split; [exact Hwidth|]. split; [exact Hwindow|].
      split; [exact Haccept|]. split; [exact Hallow|].
      exact (conj Hwalk_bus Hcache).
    + eapply scalar_exact_board_source_raw_integer_translated_misaligned_clint_singleton_store_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, pa, walk, tlb_data.
      exact (conj Hfetch (conj Hbus (conj Hopcode (conj Hw (conj Halign (conj Hactive
        (conj Hgeometry (conj Hwalk (conj Hwalk_bus Hwindow))))))))).
    + subst w.
      eapply scalar_exact_board_source_raw_integer_translated_misaligned_clint_w8_singleton_store_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, pa, walk, tlb_data.
      exact (conj Hfetch (conj Hbus (conj Hopcode (conj Halign (conj Hactive
        (conj Hgeometry (conj Hwalk (conj Hwalk_bus Hwindow)))))))).
    + assert (Hpa : pa = va).
      { destruct (scalar_source_direct_translation_ram_deterministic
          (vb_ram_base board) (vb_ram_size board) (sys_ram sys) cfg cs tlb priv
          AccStore va walk (TransOk pa tlb_data) [] (TransOk va tlb)
          Hwalk (TransDirect_Bare cfg cs tlb priv AccStore va Hbare)
          Hwalk_bus ltac:(constructor)) as (_ & Hresult).
        now injection Hresult. }
      subst pa.
      eapply scalar_exact_board_source_raw_integer_bare_misaligned_clint_store_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w.
      exact (conj Hfetch (conj Hbus (conj Hopcode (conj Halign (conj Hbare Hwindow))))).
    + subst w.
      eapply scalar_exact_board_source_raw_integer_misaligned_sig_w2_store_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic.
      exact (conj Hfetch (conj Hbus (conj Hopcode (conj Halign
        (ex_intro _ pa (ex_intro _ walk (ex_intro _ tlb_data
          (conj Hwalk (conj Hwalk_bus Hsig))))))))).
    + subst w.
      eapply scalar_exact_board_source_raw_integer_misaligned_sig_w4_store_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic.
      exact (conj Hfetch (conj Hbus (conj Hopcode (conj Halign
        (ex_intro _ pa (ex_intro _ walk (ex_intro _ tlb_data
          (conj Hwalk (conj Hwalk_bus Hsig))))))))).
    + subst w.
      assert (Hpa_align : is_aligned pa W8 = false).
      { rewrite (scalar_exact_board_translated_alignment_eq cs priv AccStore tlb
          va walk pa tlb_data W8 Hwalk). exact Halign. }
      assert (Hnative : (scalar_first_denied
          (scalar_physical_checks cs eff AccStore pa 8 pma_mmio_attrs) = None ->
          scalar_sig_native_store_target pa (scalar_uniform_width pa 8) = ScalarSigRejected) ->
        scalar_exact_board_source_raw_integer_misaligned_sig_w8_store_fault_case sys h).
      { intro Hreject. split; [exact Hwait|]. split; [exact Hnone|].
        exists raw, fetch_txns, tlb, ic.
        split; [exact Hfetch|]. split; [exact Hbus|]. split; [exact Hopcode|].
        split; [exact Halign|]. exists pa, walk, tlb_data.
        exact (conj Hwalk (conj Hwalk_bus (conj Hsig Hreject))). }
      destruct (scalar_first_denied
        (scalar_physical_checks cs eff AccStore pa 8 pma_mmio_attrs)) eqn:Hdenied.
      * eapply scalar_exact_board_source_raw_integer_misaligned_sig_w8_store_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | apply Hnative | exact Hrun].
        discriminate.
      * destruct (scalar_sig_misaligned_store_first_native_rejected_or_platform pa Hpa_align)
          as [Hreject | (Hpa & Hchunk)].
        -- eapply scalar_exact_board_source_raw_integer_misaligned_sig_w8_store_fault_step;
             [exact Hmachine | exact Hexit | exact Htick | apply Hnative | exact Hrun].
           exact (fun _ => Hreject).
        -- subst pa.
           set (pa := scalar_board_sig_platform_write_pa_focused) in *.
           pose proof (scalar_first_denied_none_all_allowed _ Hdenied) as Hall.
           assert (Hchecks : scalar_physical_checks cs eff AccStore pa 8 pma_mmio_attrs =
             [(pa, W4, pmp_check (csr_pmp cs) eff pa W4 AccStore);
              (bv_add_Z pa 4, W4, pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore)])
             by reflexivity.
           rewrite Hchecks, List.Forall_forall in Hall.
           assert (Hallow : pmp_check (csr_pmp cs) eff pa W4 AccStore = true).
           { exact (Hall (_, _, _) (or_introl eq_refl)). }
           assert (Hafter : pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore = true).
           { exact (Hall (_, _, _) (or_intror (or_introl eq_refl))). }
           destruct (proj1 Hmachine) as (Hreach & Hcoherent & Hboundary).
           destruct (scalar_exact_board_reachable_data_profile
             initial_ram disk sectors sys h s Hreach Hboundary)
             as (Hpaging & Hsatp & _ & Hpmp & Haligned & _).
           destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
             sys h s fetch_txns raw tlb ic (sys_ram sys)
             Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
             as (_ & fetched & t_fetch & _ & Hmatch).
           destruct (sail_sig_platform_write (sys_sig sys)
             (zext64 (scalar_store_payload W4 (read_xreg h src)))) as [sig |] eqn:Hupdate.
           ++ exact (scalar_exact_board_source_raw_integer_sig_platform_split_store_fault_step
                initial_ram disk sectors i sys h s waiting final final_mem trace
                raw fetch_txns tlb ic walk tlb_data fetched t_fetch
                Hmachine Hexit Htick Hwait Hnone Hfetch Hopcode Hbus Hmatch
                Hwalk Hwalk_bus Hallow Hafter (ex_intro _ sig Hupdate) Hrun).
           ++ exact (scalar_exact_board_source_raw_integer_sig_platform_split_store_reserved_fault_step
                initial_ram disk sectors i sys h s waiting final final_mem trace
                raw fetch_txns tlb ic walk tlb_data fetched t_fetch
                Hmachine Hexit Htick Hwait Hnone Hfetch Hopcode Hbus Hmatch
                Hwalk Hwalk_bus Hallow Hafter Hupdate Hrun).
  - assert (Hactive : paged = true).
    { destruct paged eqn:Hpaged; [reflexivity|].
      destruct (scalar_source_direct_translation_ram_deterministic
        (vb_ram_base board) (vb_ram_size board) (sys_ram sys) cfg cs tlb priv AccStore va
        walk (TransFault exc) [] (TransOk va tlb)
        Hwalk (TransDirect_Bare cfg cs tlb priv AccStore va Hpaged) Hwalk_bus ltac:(constructor))
        as [_ Hresult].
      discriminate. }
    eapply scalar_exact_board_source_raw_integer_first_store_fault_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    apply Hfault. left. exact (conj Hactive (ex_intro _ exc Hwalk)).
Qed.

Theorem scalar_exact_board_source_raw_integer_misaligned_ram_store_dispatch_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_integer_misaligned_ram_store_dispatch_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_raw_integer_misaligned_ram_store_dispatch_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) Hrun).
Qed.
