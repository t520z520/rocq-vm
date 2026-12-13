(** * Dispatch aligned STORE through first translation and RAM protection. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions gmap.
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
  ScalarAccessBoardExactPmaSourceRawIntegerFirstStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerAlignedRamStoreSchedule
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessBoardExactPmaSigPlatformStoreGenerated
  ScalarAccessExecuteStore ScalarAccessBoardExactPmaSigStoreDecode
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedAlignedSigStoreSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedAlignedSigStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerAlignedClintStoreFaultSchedule
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaSourceRawIntegerAlignedClintStoreSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedAlignedSigNativeStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerBareAlignedSigNativeStoreFaultSchedule
  ScalarAccessBoardExactPmaStorePmaCases.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaSourceRawIntegerBareAlignedSigStoreRetireSchedule.

Import ListNotations.
Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_raw_integer_aligned_sig_store_route sys h w pa src : Prop :=
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  (w = W4 /\ pmp_check (csr_pmp cs) eff pa W4 AccStore = true /\
   exists sig,
    pa = scalar_board_sig_version_write_pa_focused \/
    (pa = scalar_board_sig_platform_write_pa_focused /\
     sail_sig_platform_write (sys_sig sys)
       (zext64 (scalar_store_payload W4 (read_xreg h src))) = Some sig)) \/
  (w = W4 /\ translation_active cs eff = true /\
   range_contains sail_sig_base sail_sig_size pa W4 = true /\
   pmp_check (csr_pmp cs) eff pa W4 AccStore = true /\
   (scalar_sig_native_store_target pa W4 = ScalarSigRejected \/
    (pa = scalar_board_sig_platform_write_pa_focused /\
     scalar_sig_native_store_target pa W4 = ScalarSigPlatform /\
     sail_sig_platform_write (sys_sig sys)
       (zext64 (scalar_store_payload W4 (read_xreg h src))) = None))) \/
  (range_contains sail_sig_base sail_sig_size pa w = true /\
   pmp_check (csr_pmp cs) eff pa w AccStore = true /\
   ((translation_active cs eff = true /\
     scalar_sig_native_store_target pa w = ScalarSigRejected) \/
    (translation_active cs eff = false /\
     scalar_exact_board_bare_aligned_sig_store_rejected sys pa w (read_xreg h src)))).

Definition scalar_exact_board_raw_integer_aligned_store_route sys h tlb (ic : ICacheState) w va src : Prop :=
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  forall pa tlb_data walk,
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) ->
      bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) ->
      pma_check_access cfg pa w AccStore false false = None \/
      pmp_check (csr_pmp cs) eff pa w AccStore = false \/
      (pmp_check (csr_pmp cs) eff pa w AccStore = true /\
       range_contains (vb_ram_base board) (vb_ram_size board) pa w = true /\
       icache_byte_matches_ram
         (mem_write_bytes (sys_ram sys) pa (word_to_le_bytes w (read_xreg h src))) ic) \/
      scalar_exact_board_raw_integer_aligned_sig_store_route sys h w pa src \/
      (exists native, scalar_clint_window pa (width_bytes_Z w) /\
       sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w = Some native /\
       pmp_check (csr_pmp cs) eff pa w AccStore = true) \/
      (bv_unsigned pa < 0x020C0000 /\
       0x02000000 < bv_unsigned pa + width_bytes_Z w /\
       scalar_clint_native_register_rejected pa w).

Lemma scalar_exact_board_raw_integer_aligned_translated_sig_store_route sys h w pa src :
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  translation_active cs eff = true ->
  range_contains sail_sig_base sail_sig_size pa w = true ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  scalar_exact_board_raw_integer_aligned_sig_store_route sys h w pa src.
Proof.
  intros cs eff Hactive Hrange Hallow.
  unfold scalar_exact_board_raw_integer_aligned_sig_store_route; cbv zeta.
  destruct (scalar_sig_native_store_target pa w) eqn:Hdecode.
  - apply scalar_sig_native_store_version in Hdecode as [Hpa ->].
    left. split; [reflexivity|]. split; [exact Hallow|].
    exists (sys_sig sys). now left.
  - pose proof (proj1 (scalar_sig_native_store_platform pa w) Hdecode) as [Hpa ->].
    destruct (sail_sig_platform_write (sys_sig sys)
      (zext64 (scalar_store_payload W4 (read_xreg h src)))) as [sig |] eqn:Hwrite.
    + left. split; [reflexivity|]. split; [exact Hallow|].
      exists sig. right. exact (conj Hpa eq_refl).
    + right; left. split; [reflexivity|]. split; [exact Hactive|].
      split; [exact Hrange|]. split; [exact Hallow|].
      right. exact (conj Hpa (conj Hdecode eq_refl)).
  - right; right. split; [exact Hrange|]. split; [exact Hallow|].
    left. exact (conj Hactive eq_refl).
Qed.

Lemma scalar_exact_board_raw_integer_aligned_store_route_from_cache sys h tlb ic w va src :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  (forall pa tlb_data walk,
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) ->
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) ->
    pmp_check (csr_pmp cs) eff pa w AccStore = true ->
    range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
    icache_byte_matches_ram
      (mem_write_bytes (sys_ram sys) pa (word_to_le_bytes w (read_xreg h src))) ic) ->
  scalar_exact_board_raw_integer_aligned_store_route sys h tlb ic w va src.
Proof.
  intros cs priv eff Hcache.
  intros pa tlb_data walk Hwalk Hbus.
  destruct (pmp_check (csr_pmp cs) eff pa w AccStore) eqn:Hpmp.
  2: { right; now left. }
  destruct (scalar_exact_board_store_pma_cases pa (width_bytes_Z w)
    ltac:(destruct w; reflexivity))
    as [Hpma | [(_ & Hsig_bounds) | [(_ & Hclint) | (_ & Hram)]]].
  - left. exact Hpma.
  - assert (Hrange : range_contains sail_sig_base sail_sig_size pa w = true).
    { unfold range_contains. now apply bool_decide_eq_true. }
    do 3 right. left.
    destruct (translation_active cs eff) eqn:Hactive.
    + exact (scalar_exact_board_raw_integer_aligned_translated_sig_store_route sys h w pa src
        Hactive Hrange Hpmp).
    + assert (Hrejected : scalar_exact_board_bare_aligned_sig_store_rejected sys pa w (read_xreg h src) ->
          scalar_exact_board_raw_integer_aligned_sig_store_route sys h w pa src).
      { intros Hreject. do 2 right. split; [exact Hrange|]. split; [exact Hpmp|].
        right. exact (conj Hactive Hreject). }
      destruct (scalar_sig_native_store_target pa w) eqn:Hdecode.
      * apply scalar_sig_native_store_version in Hdecode as [Hpa ->].
        left. split; [reflexivity|]. split; [exact Hpmp|].
        exists (sys_sig sys). now left.
      * pose proof (proj1 (scalar_sig_native_store_platform pa w) Hdecode) as [Hpa ->].
        destruct (sail_sig_platform_write (sys_sig sys)
          (zext64 (scalar_store_payload W4 (read_xreg h src)))) as [sig |] eqn:Hwrite.
        -- left. split; [reflexivity|]. split; [exact Hpmp|].
           exists sig. right. exact (conj Hpa Hwrite).
        -- apply Hrejected. right. exact (conj eq_refl (conj Hpa Hwrite)).
      * apply Hrejected. now left.
  - destruct (sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w)
      as [native |] eqn:Hnative.
    + do 4 right. left. exists native. exact (conj Hclint (conj eq_refl Hpmp)).
    + do 5 right. destruct Hclint as [Hbase Htop].
      assert (Hwidth : 0 < width_bytes_Z w) by (destruct w; reflexivity).
      split; [clear -Htop Hwidth; lia|].
      split; [clear -Hbase Hwidth; lia|exact Hnative].
  - do 2 right. left. split; [exact Hpmp|].
    assert (Hrange : range_contains (vb_ram_base board) (vb_ram_size board) pa w = true).
    { unfold range_contains. apply bool_decide_eq_true. exact Hram. }
    split; [exact Hrange|]. exact (Hcache pa tlb_data walk Hwalk Hbus Hpmp Hrange).
Qed.


Definition scalar_exact_board_source_raw_integer_aligned_ram_store_dispatch_case sys h : Prop :=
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
    is_aligned va w = true /\
    scalar_exact_board_raw_integer_aligned_store_route sys h tlb ic w va src.

Definition scalar_exact_board_source_raw_integer_aligned_ram_store_dispatch_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_integer_aligned_ram_store_dispatch_case sys h.

Theorem scalar_exact_board_source_raw_integer_aligned_ram_store_dispatch_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_aligned_ram_store_dispatch_case sys h ->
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
  unfold scalar_exact_board_raw_integer_aligned_store_route in Hroute.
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
  assert (Hfault : ((translation_active cs eff = true /\
        exists exc, translate_addr_direct cfg cs tlb priv AccStore va walk (TransFault exc)) \/
       (exists pa tlb_data,
        translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) /\
        (pmp_check (csr_pmp cs) eff pa w AccStore = false \/
         pma_check_access cfg pa w AccStore false false = None))) ->
    scalar_exact_board_source_raw_integer_first_store_fault_case sys h).
  { intro Hwhy.
    split; [exact Hwait|]. split; [exact Hnone|].
    exists raw, fetch_txns, tlb, ic, w, (width_bytes_Z w), walk.
    split; [exact Hfetch|]. split; [exact Hbus|]. split; [exact Hopcode|].
    split; [left; exact (conj Halign eq_refl)|]. split; [exact Hwalk_bus|].
    destruct Hwhy as [Htranslation | (pa & tlb_data & Htranslate & Hprotect)].
    - now left.
    - right. exists pa, tlb_data. exact (conj Htranslate (or_introl (conj Halign Hprotect))). }
  destruct result as [pa tlb_data | exc].
  - destruct (Hroute pa tlb_data walk Hwalk Hwalk_bus) as [Hpma | [Hpmp | [(Hallow & Hrange & Hcache) |
      [[(Hword & Hallow & sig & Hsig) |
        [(Hword & Hactive & Hrange & Hallow & Hsig_fault) |
         (Hrange & Hallow & Hsig_native)]] |
       [(native & Hwindow & Hnative & Hallow) | (Hupper & Hlower & Hrejected)]]]]].
    + eapply scalar_exact_board_source_raw_integer_first_store_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      apply Hfault. right. exists pa, tlb_data. exact (conj Hwalk (or_intror Hpma)).
    + eapply scalar_exact_board_source_raw_integer_first_store_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      apply Hfault. right. exists pa, tlb_data. exact (conj Hwalk (or_introl Hpmp)).
    + eapply scalar_exact_board_source_raw_integer_aligned_ram_store_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, pa, tlb_data, walk.
      repeat (first [assumption | progress split]).
    + subst w.
      destruct (translation_active cs (effective_priv cs priv AccStore)) eqn:Hactive.
      * eapply scalar_exact_board_source_raw_integer_translated_aligned_sig_store_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|].
        exists raw, fetch_txns, tlb, ic, pa, walk, tlb_data, sig.
        exact (conj Hfetch (conj Hbus (conj Hopcode (conj Halign (conj Hwalk
          (conj Hwalk_bus (conj Hallow (conj Hactive Hsig)))))))).
      * assert (Hpa : pa = va).
        { destruct (scalar_source_direct_translation_ram_deterministic
            (vb_ram_base board) (vb_ram_size board) (sys_ram sys) cfg cs tlb priv AccStore va
            walk (TransOk pa tlb_data) [] (TransOk va tlb)
            Hwalk (TransDirect_Bare cfg cs tlb priv AccStore va Hactive) Hwalk_bus ltac:(constructor))
            as [_ Hresult].
          now injection Hresult. }
        subst pa.
        eapply scalar_exact_board_source_raw_integer_bare_aligned_sig_store_retire_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|].
        destruct Hsig as [Hversion | Hplatform].
        -- exists raw, fetch_txns, tlb, ic, (sys_sig sys).
           exact (conj Hfetch (conj Hbus (conj Hopcode
             (conj (or_introl (conj Hversion eq_refl)) (conj Hactive Hallow))))).
        -- exists raw, fetch_txns, tlb, ic, sig.
           exact (conj Hfetch (conj Hbus (conj Hopcode
             (conj (or_intror Hplatform) (conj Hactive Hallow))))).
    + subst w.
      eapply scalar_exact_board_source_raw_integer_translated_aligned_sig_store_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, pa, walk, tlb_data.
      exact (conj Hfetch (conj Hbus (conj Hopcode (conj Halign (conj Hactive
        (conj Hwalk (conj Hwalk_bus (conj Hrange (conj Hallow Hsig_fault))))))))).
    + destruct Hsig_native as [(Hactive & Hsig_native) | (Hactive & Hsig_native)].
      * eapply scalar_exact_board_source_raw_integer_translated_aligned_sig_native_store_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|].
        exists raw, fetch_txns, tlb, ic, w, pa, walk, tlb_data.
        exact (conj Hfetch (conj Hbus (conj Hopcode (conj Halign (conj Hactive
          (conj Hwalk (conj Hwalk_bus (conj Hrange (conj Hallow Hsig_native))))))))).
      * assert (Hpa : pa = va).
        { destruct (scalar_source_direct_translation_ram_deterministic
            (vb_ram_base board) (vb_ram_size board) (sys_ram sys) cfg cs tlb priv AccStore va
            walk (TransOk pa tlb_data) [] (TransOk va tlb)
            Hwalk (TransDirect_Bare cfg cs tlb priv AccStore va Hactive) Hwalk_bus ltac:(constructor))
            as [_ Hresult].
          now injection Hresult. }
        subst pa.
        eapply scalar_exact_board_source_raw_integer_bare_aligned_sig_native_store_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|].
        exists raw, fetch_txns, tlb, ic, w.
        exact (conj Hfetch (conj Hbus (conj Hopcode (conj Halign
          (conj Hactive (conj Hrange (conj Hallow Hsig_native))))))).
    + eapply scalar_exact_board_source_raw_integer_aligned_clint_store_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, pa, native, walk, tlb_data.
      exact (conj Hfetch (conj Hbus (conj Hopcode (conj Halign (conj Hwalk
        (conj Hwalk_bus (conj Hwindow (conj Hnative Hallow)))))))).
    + eapply scalar_exact_board_source_raw_integer_aligned_clint_store_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, pa, tlb_data, walk.
      exact (conj Hfetch (conj Hbus (conj Hopcode (conj Halign (conj Hwalk
        (conj Hwalk_bus (conj Hupper (conj Hlower (or_intror Hrejected))))))))).
  - assert (Hactive : translation_active cs eff = true).
    { destruct (translation_active cs eff) eqn:Hactive; [reflexivity|].
      destruct (scalar_source_direct_translation_ram_deterministic
        (vb_ram_base board) (vb_ram_size board) (sys_ram sys) cfg cs tlb priv AccStore va
        walk (TransFault exc) [] (TransOk va tlb)
        Hwalk (TransDirect_Bare cfg cs tlb priv AccStore va Hactive) Hwalk_bus ltac:(constructor))
        as [_ Hresult].
      discriminate. }
    eapply scalar_exact_board_source_raw_integer_first_store_fault_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    apply Hfault. left. exact (conj Hactive (ex_intro _ exc Hwalk)).
Qed.

Theorem scalar_exact_board_source_raw_integer_aligned_ram_store_dispatch_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_integer_aligned_ram_store_dispatch_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_raw_integer_aligned_ram_store_dispatch_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) Hrun).
Qed.
