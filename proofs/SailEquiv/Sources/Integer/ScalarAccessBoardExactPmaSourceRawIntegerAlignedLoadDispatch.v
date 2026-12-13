(** * Route an aligned integer LOAD using its source translation *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions gmap.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessSourceTranslationTotal
  ScalarAccessBoardAlignedLoadTranslationTrapFull MemComposition
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessSourceTranslationDeterminism ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaSourceRawIntegerAlignedRamLoadSchedule
  ScalarAccessBoardExactPmaClintTranslatedAlignedLoadDeviceVirtual
  ScalarAccessBoardExactPmaSourceRawIntegerAlignedClintLoadFaultSchedule
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultSource
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedAlignedSigLoadDeviceFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedAlignedSigLoadSuccessSchedule
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedSigPlatformLoadSource
  ScalarAccessBoardExactPmaSourceRawIntegerAlignedClintLoadSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerAlignedLoadProtectionFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerAlignedLoadTranslationFaultSchedule.

Import ListNotations.
Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessAlignedVirtualLoad
  ScalarAccessBoardExactPmaSourceRawIntegerSingletonRomLoadSchedule
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaBareSigWordLoadBody
  ScalarAccessBoardExactPmaClintAlignedLoadDeviceVirtual
  ScalarAccessBoardExactPmaSourceRawIntegerBareAlignedSigLoadDeviceFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerBareAlignedClintLoadSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerBareAlignedClintLoadDeviceFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerBareAlignedSigLoadSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerBareAlignedNarrowClintLoadDeviceFaultSchedule
  ScalarAccessBoardExactPmaAlignedLoadPmaCases ScalarAccessTranslatedAlignment
  ScalarAccessSourceTranslationDeterminism ScalarAccessBoardExactPmaClintAlignedRejectedDecoder.

Definition scalar_exact_board_raw_integer_aligned_load_route sys h tlb w va : Prop :=
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  forall pa tlb_data walk,
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) ->
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) ->
    (pmp_check (csr_pmp cs) eff pa w AccLoad = false \/
     pma_check_access cfg pa w AccLoad false false = None) \/
    (pmp_check (csr_pmp cs) eff pa w AccLoad = true /\
     (range_contains (vb_ram_base board) (vb_ram_size board) pa w = true \/
      (translation_active cs eff = true /\ scalar_clint_window pa (width_bytes_Z w) /\
       ~ scalar_clint_native_register_rejected pa w))) \/
    (translation_active cs eff = true /\ scalar_clint_window pa (width_bytes_Z w) /\
     scalar_clint_translated_aligned_load_fault_cause pa w cs eff) \/
    (translation_active cs eff = true /\
     range_contains sail_sig_base sail_sig_size pa w = true /\
     scalar_sig_load_register_rejected pa w /\
     pmp_check (csr_pmp cs) eff pa w AccLoad = true) \/
    (w = W4 /\ translation_active cs eff = true /\
     (pa = scalar_sig_version_load_pa \/ pa = scalar_sig_platform_load_pa) /\
     pmp_check (csr_pmp cs) eff pa W4 AccLoad = true) \/
    (translation_active cs eff = false /\
     pmp_check (csr_pmp cs) eff va w AccLoad = true /\
     ((w = W4 /\ exists platform, va = scalar_bare_sig_word_pa platform) \/
      (range_contains sail_sig_base sail_sig_size va w = true /\
       scalar_sig_load_register_rejected va w) \/
      (scalar_clint_window va (width_bytes_Z w) /\
       ~ scalar_clint_native_register_rejected va w) \/
      scalar_clint_aligned_wide_load_device_scope va w \/
      scalar_clint_aligned_narrow_load_device_scope va w)) \/
    scalar_exact_board_memory_read_range true cs eff pa (width_bytes w).

Theorem scalar_exact_board_raw_integer_aligned_load_route_total sys h tlb w va :
  is_aligned va w = true ->
  scalar_exact_board_raw_integer_aligned_load_route sys h tlb w va.
Proof.
  intro Halign. unfold scalar_exact_board_raw_integer_aligned_load_route.
  cbv zeta. intros pa tlb_data walk Hwalk Hwalk_bus.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (eff := effective_priv cs priv AccLoad) in *.
  pose proof (translate_addr_direct_success_preserves_alignment _ _ _ _ _ _ _ _ _ _
    Hwalk Halign) as Hpa_align.
  destruct (scalar_exact_board_aligned_load_cases cs eff pa w Hpa_align)
    as [Hpma | [[attrs [Hpma Hpmp]] | (Hpmp & [Hsig | [Hclint | [from_rom Hmemory]]])]].
  - left; right. exact Hpma.
  - left; left. exact Hpmp.
  - assert (Hregister :
      (w = W4 /\ (pa = scalar_sig_version_load_pa \/ pa = scalar_sig_platform_load_pa)) \/
      scalar_sig_load_register_rejected pa w).
    { destruct w; try (right; intros Heq; discriminate).
      destruct (decide (pa = scalar_sig_version_load_pa)) as [Hv | Hv];
        [left; now split; [|left]|].
      destruct (decide (pa = scalar_sig_platform_load_pa)) as [Hp | Hp];
        [left; now split; [|right]|].
      right; intros _. now split. }
    destruct (translation_active cs eff) eqn:Hactive.
    + destruct Hregister as [(Hw & Hregister) | Hreject].
      * do 4 right. left. subst w. exact (conj eq_refl (conj eq_refl (conj Hregister Hpmp))).
      * do 3 right. left. exact (conj eq_refl (conj Hsig (conj Hreject Hpmp))).
    + assert (Hpa : pa = va).
      { assert (Hbare : translate_addr_direct cfg cs tlb priv AccLoad va [] (TransOk va tlb)).
        { constructor. exact Hactive. }
        destruct (scalar_source_direct_translation_ram_deterministic
          (vb_ram_base board) (vb_ram_size board) (sys_ram sys) cfg cs tlb priv
          AccLoad va walk (TransOk pa tlb_data) [] (TransOk va tlb)
          Hwalk Hbare Hwalk_bus ltac:(constructor)) as (_ & Hresult).
        now injection Hresult. }
      subst pa. do 5 right. left. split; [reflexivity|]. split; [exact Hpmp|].
      destruct Hregister as [(Hw & [Hv | Hp]) | Hreject].
      * left. split; [exact Hw|]. now exists false.
      * left. split; [exact Hw|]. now exists true.
      * right; left. now split.
  - assert (Hnative : scalar_clint_native_register_rejected pa w \/
        ~ scalar_clint_native_register_rejected pa w).
    { unfold scalar_clint_native_register_rejected.
      destruct (sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w);
        [right; discriminate|now left]. }
    destruct (translation_active cs eff) eqn:Hactive.
    + destruct Hnative as [Hreject | Haccept].
      * do 2 right. left. refine (conj eq_refl (conj Hclint (or_intror _))). now split.
      * right; left. split; [exact Hpmp|]. right. now split.
    + assert (Hpa : pa = va).
      { assert (Hbare : translate_addr_direct cfg cs tlb priv AccLoad va [] (TransOk va tlb)).
        { constructor. exact Hactive. }
        destruct (scalar_source_direct_translation_ram_deterministic
          (vb_ram_base board) (vb_ram_size board) (sys_ram sys) cfg cs tlb priv
          AccLoad va walk (TransOk pa tlb_data) [] (TransOk va tlb)
          Hwalk Hbare Hwalk_bus ltac:(constructor)) as (_ & Hresult).
        now injection Hresult. }
      subst pa. do 5 right. left. split; [reflexivity|]. split; [exact Hpmp|].
      destruct Hnative as [Hreject | Haccept].
      * do 3 right.
        assert (Hrem : Z.rem (bv_unsigned va) (width_bytes_Z w) = 0).
        { unfold is_aligned in Halign. apply bool_decide_eq_true_1 in Halign.
          rewrite Z.rem_mod_nonneg; [exact Halign|apply bv_unsigned_in_range|destruct w; reflexivity]. }
        destruct w.
        -- right. exact (conj (or_introl eq_refl) (conj Hclint Hrem)).
        -- right. exact (conj (or_intror eq_refl) (conj Hclint Hrem)).
        -- left. exact (conj (or_introl eq_refl) (conj Hclint (conj Hrem Hreject))).
        -- left. exact (conj (or_intror eq_refl) (conj Hclint (conj Hrem Hreject))).
      * do 2 right. left. now split.
  - destruct from_rom.
    + do 6 right. exact Hmemory.
    + right; left. split; [exact Hpmp|]. left. exact (proj2 Hmemory).
Qed.

Definition scalar_exact_board_source_raw_integer_aligned_load_dispatch_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists raw fetch_txns tlb ic w signed,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    let rs := bv_extract 15 5 raw in
    let rd := bv_extract 7 5 raw in
    let imm := bv_extract 20 12 raw in
    raw = encode_load w signed imm rs rd /\
    (w = W8 -> signed = true) /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    is_aligned va w = true /\
    scalar_exact_board_raw_integer_aligned_load_route sys h tlb w va.

Definition scalar_exact_board_source_raw_integer_aligned_load_dispatch_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_integer_aligned_load_dispatch_case sys h.

Theorem scalar_exact_board_source_raw_integer_aligned_load_dispatch_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_aligned_load_dispatch_case sys h ->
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
    (Hwait & Hnone & raw & fetch_txns & tlb & ic & w & signed & Hfetch & Hbus &
     Hopcode & Hwidth & Halign & Hroute) Hrun.
  set (rs := bv_extract 15 5 raw) in *.
  set (imm := bv_extract 20 12 raw) in *.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  destruct (scalar_sail_board_direct_translation_total 0x80000000 0 cs tlb priv
    AccLoad va (sys_ram sys) ltac:(split; [reflexivity | apply Z.le_refl]))
    as (walk & result & Hwalk & Hwalk_bus & _).
  destruct result as [pa tlb_data | exc].
  - destruct (Hroute pa tlb_data walk Hwalk Hwalk_bus)
      as [Hdenied | [(Hpermit & [Hram | (Hactive & Hclint & Hnative)]) |
        [(Hactive & Hclint & Hcause) | [(Hactive & Hsig & Hreject & Hpermit) |
          [(Hword & Hactive & Hsig & Hpermit) | [(Hbare & Hpermit & Hdevice) | Hrom]]]]]].
    + eapply scalar_exact_board_source_raw_integer_aligned_load_protection_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, pa, tlb_data, walk.
      exact (conj Hfetch (conj Hbus (conj Hopcode (conj Hwidth (conj Halign
        (conj Hwalk (conj Hwalk_bus Hdenied))))))).
    + eapply scalar_exact_board_source_raw_integer_aligned_ram_load_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, pa, tlb_data, walk.
      exact (conj Hfetch (conj Hbus (conj Hopcode (conj Hwidth (conj Halign
        (conj Hwalk (conj Hwalk_bus (conj Hpermit Hram)))))))).
    + eapply scalar_exact_board_source_raw_integer_aligned_clint_load_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, pa, tlb_data, walk.
      exact (conj Hfetch (conj Hbus (conj Hopcode (conj Hwidth (conj Halign
        (conj Hactive (conj Hwalk (conj Hwalk_bus (conj Hpermit (conj Hclint Hnative)))))))))).
    + eapply scalar_exact_board_source_raw_integer_aligned_clint_load_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, pa, tlb_data, walk.
      exact (conj Hfetch (conj Hbus (conj Hopcode (conj Hwidth (conj Halign
        (conj Hwalk (conj Hwalk_bus (conj Hactive (conj Hclint Hcause))))))))).
    + eapply scalar_exact_board_source_raw_integer_translated_aligned_sig_load_device_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, pa, tlb_data, walk.
      exact (conj Hfetch (conj Hbus (conj Hopcode (conj Hwidth (conj Halign
        (conj Hwalk (conj Hwalk_bus (conj Hactive (conj Hsig (conj Hreject Hpermit)))))))))).
    + subst w.
      eapply scalar_exact_board_source_raw_integer_translated_aligned_sig_load_success_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, signed, pa, tlb_data, walk.
      exact (conj Hfetch (conj Hbus (conj Hopcode (conj Halign (conj Hwalk
        (conj Hwalk_bus (conj Hactive (conj Hsig Hpermit)))))))).
    + destruct Hdevice as [(Hword & platform & Hsig) |
        [(Hrange & Hreject) | [(Hwindow & Haccept) | [Hscope | Hnarrow]]]].
      * subst w.
        eapply scalar_exact_board_source_raw_integer_bare_aligned_sig_load_success_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|].
        exists raw, fetch_txns, tlb, ic, signed, platform.
        exact (conj Hfetch (conj Hbus (conj Hopcode (conj Halign
          (conj Hbare (conj Hsig Hpermit)))))).
      * eapply scalar_exact_board_source_raw_integer_bare_aligned_sig_load_device_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|].
        exists raw, fetch_txns, tlb, ic, w, signed.
        exact (conj Hfetch (conj Hbus (conj Hopcode (conj Hwidth (conj Halign
          (conj Hbare (conj Hrange (conj Hreject Hpermit)))))))).
      * eapply scalar_exact_board_source_raw_integer_bare_aligned_clint_load_success_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|].
        exists raw, fetch_txns, tlb, ic, w, signed.
        exact (conj Hfetch (conj Hbus (conj Hopcode (conj Hwidth (conj Halign
          (conj Hbare (conj Hwindow (conj Haccept Hpermit)))))))).
      * eapply scalar_exact_board_source_raw_integer_bare_aligned_clint_load_device_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|].
        exists raw, fetch_txns, tlb, ic, w, signed.
        exact (conj Hfetch (conj Hbus (conj Hopcode (conj Hwidth
          (conj Hbare (conj Hscope Hpermit)))))).
      * eapply scalar_exact_board_source_raw_integer_bare_aligned_narrow_clint_load_device_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|].
        exists raw, fetch_txns, tlb, ic, w, signed.
        exact (conj Hfetch (conj Hbus (conj Hopcode (conj Hwidth
          (conj Hbare (conj Hnarrow Hpermit)))))).
    + eapply scalar_exact_board_source_raw_integer_singleton_rom_load_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, pa, tlb_data, walk.
      exact (conj Hfetch (conj Hbus (conj Hopcode (conj Hwidth
        (conj (scalar_virtual_ranges_aligned va w _ Halign)
          (conj Hwalk (conj Hwalk_bus Hrom))))))).
  - assert (Hfault : exists page : bool, exc = if page then ExcLoadPageFault else ExcLoadAccessFault).
    { destruct (scalar_direct_translation_fault_kind cfg cs tlb priv AccLoad va walk exc Hwalk)
        as [Hpage | Haccess].
      - exists true. exact Hpage.
      - exists false. exact Haccess. }
    destruct Hfault as (page & Heq). subst exc.
    eapply scalar_exact_board_source_raw_integer_aligned_load_translation_fault_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    split; [exact Hwait|]. split; [exact Hnone|].
    exists raw, fetch_txns, tlb, ic, w, signed, page, walk.
    exact (conj Hfetch (conj Hbus (conj Hopcode (conj Hwidth (conj Halign
      (conj Hwalk Hwalk_bus)))))).
Qed.

Theorem scalar_exact_board_source_raw_integer_aligned_load_dispatch_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_integer_aligned_load_dispatch_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_raw_integer_aligned_load_dispatch_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) Hrun).
Qed.
