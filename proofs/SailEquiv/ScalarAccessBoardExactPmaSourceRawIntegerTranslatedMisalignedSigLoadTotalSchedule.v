(** * Source replay for a misaligned raw integer LOAD in one translated SIG range *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps Decode PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull BoundaryOutcomeAgreement SeqMacroOutcome MacroSchedule
  MemComposition ScalarAccessPointerMask ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaKnownSourceFetchMatch ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaFetchCoherence ICacheBoundary ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessSourceRamTrace BoardMmioTrace ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStore ScalarAccessBoardRamPma
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultRound
  ScalarAccessBoardExactPmaTranslatedSigMisalignedLoadFirstFaultBody
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultSource
  ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessBoardExactPmaBoundary.

Open Scope Z_scope.
Import ListNotations.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaTranslatedSigMisalignedLoadCases
  ScalarAccessBoardExactPmaTranslatedSigPlatformSplitLoadBody
  ScalarAccessBoardExactPmaTranslatedSigPlatformSplitLoadSource
  ScalarAccessBoardExactPmaTranslatedSigPlatformSplitLoadPmpBody
  ScalarAccessBoardExactPmaTranslatedSigPlatformLoadSource.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_integer_translated_misaligned_sig_load_total_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists raw fetch_txns tlb ic w signed pa tlb_data walk,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    let rs := bv_extract 15 5 raw in
    let rd := bv_extract 7 5 raw in
    let imm := bv_extract 20 12 raw in
    raw = encode_load w signed imm rs rd /\
    (w = W8 -> signed = true) /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccLoad in
    is_aligned va w = false /\
    translation_active cs eff = true /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) /\
    range_contains sail_sig_base sail_sig_size pa w = true /\
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys).

Definition scalar_exact_board_source_raw_integer_translated_misaligned_sig_load_total_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h, R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_integer_translated_misaligned_sig_load_total_case sys h.

Theorem scalar_exact_board_source_raw_integer_translated_misaligned_sig_load_total_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_translated_misaligned_sig_load_total_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' observation,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h observation sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome observation).
Proof.
  intros [(Hreach & Hcoherent & Hboundary) HpmmM] Hexit Htick Hcase Hrun.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Haligned_pc & Hepc & Hsd & Hstatus_bits & Hvec & Hpmm).
  destruct Hcase as (Hwait & Hnone & raw & fetch_txns & tlb & ic & w & signed & pa & tlb_data & walk
    & Hfetch & Hfetch_bus & Hopcode & Hwidth & Halign & Hactive & Htranslation & Hrange & Hwalk).
  set (rs := bv_extract 15 5 raw) in *.
  set (rd := bv_extract 7 5 raw) in *.
  set (imm := bv_extract 20 12 raw) in *.
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccLoad).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule sys h s fetch_txns raw tlb ic
    (sys_ram sys) Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned_pc Hfetch Hfetch_bus)
    as (_ & fetched & t_fetch & Hfetch_safe & Hmatch).
  assert (Hencoded :
    scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
      (sys_rom sys) (sys_ram sys) fetch_txns
      (FetchOk 4 (encode_load w signed imm rs rd) (decode32 (encode_load w signed imm rs rd)) tlb ic)
      (ST.F_Base (encode_load w signed imm rs rd)) tlb fetched t_fetch).
  { pose proof Hmatch as Hmatch_encoded. rewrite Hopcode in Hmatch_encoded. exact Hmatch_encoded. }
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  set (h_read := set_icache (set_tlb h tlb) ic).
  assert (Hpa_align : is_aligned pa w = false).
  { rewrite (scalar_exact_board_translated_alignment_eq cs priv AccLoad tlb
      va walk pa tlb_data w Htranslation). exact Halign. }
  assert (Hbody : exists target,
    scalar_exact_board_translated_load_access_fault_body sys h_read va target w tlb_data
      (fun _ _ => True)).
  { assert (forget_shape : forall target matches,
      scalar_exact_board_translated_load_access_fault_body sys h_read va target w tlb_data matches ->
      scalar_exact_board_translated_load_access_fault_body sys h_read va target w tlb_data
        (fun _ _ => True)).
    { intros target matches Hbody entry Hhart Hcache Hid Hclint Hcontrols.
      destruct (Hbody entry Hhart Hcache Hid Hclint Hcontrols)
        as (translated & data & devices & trace_body & _ & Hresult).
      exists translated, data, devices, trace_body. exact (conj I Hresult). }
    destruct (scalar_exact_board_sig_misaligned_load_cases cs priv pa w Hpa_align)
      as [Hreject | (Hw & Hpa & Hallow)].
    - exists va. eapply forget_shape.
      exact (scalar_exact_board_translated_sig_misaligned_load_first_fault_body
        h_read sys va pa w walk tlb_data Halign Hrange Hreject Hactive Htranslation Hsingle Hwalk
        Hpaging Hsatp Hlegal).
    - subst pa w. exists (bv_add_Z va 4).
      destruct (pmp_check (csr_pmp cs) eff scalar_sig_platform_split_high_pa W4 AccLoad) eqn:Hafter.
      + eapply forget_shape.
        exact (scalar_exact_board_translated_sig_platform_split_load_device_fault_body
          h_read sys va walk tlb_data Hactive Htranslation Hallow Hafter Hsingle Hwalk Hpaging Hsatp Hlegal).
      + eapply forget_shape.
        exact (scalar_exact_board_translated_sig_platform_split_load_pmp_fault_body
          h_read sys va walk tlb_data Hactive Htranslation Hallow Hafter Hsingle Hwalk Hpaging Hsatp Hlegal). }
  destruct Hbody as [target Hbody].
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { apply Hpmm. intros _. exact HpmmM. }
  set (code := exception_code ExcLoadAccessFault).
  set (htrap := apply_trap (set_icache (set_tlb h tlb_data) ic) false code target).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  destruct (@scalar_exact_board_translated_load_access_fault_from_fetch SailFloatOps
    sys h s (input_step_no i) signed imm rs rd w tlb ic tlb_data fetch_txns fetched t_fetch target _
    Hwidth Hboundary Hwait Hnone Hfetch_safe Hencoded Hpaging Hsatp Hstatus Hlegal
    Heffective_pmm Hbody Hepc Hsd (fun _ => Hstatus_bits) (Hvec code))
    as (expected & expected_trace & data_trace & devices & _ & _
      & Hsource & Hcanonical & Hobserved & Hclock & Hnext & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hcanonical)
    as (Hwaiting & Hendpoint & Hmemory & Htrace).
  subst expected expected_trace.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h (sys_ram sys)
    fetch_txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(split; [reflexivity | apply Z.le_refl])
    Hcoherent Hfetch Hfetch_bus)) as Hcoherent_fetch.
  assert (Hnext_boundary : @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys_final htrap final).
  { split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM)].
    split.
    - eapply rt_trans; [exact Hreach|].
      destruct Hclock as [[Hschedule _ _] _].
      exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hschedule).
    - split; [|exact Hnext].
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache htrap)).
      assert (Htrap_cache : forall hs irq trap_code tval,
          hart_icache (apply_trap hs irq trap_code tval) = hart_icache hs).
      { intros hs irq trap_code tval. unfold apply_trap.
        destruct (take_trap (hart_csr hs) (hart_priv hs) (hart_pc hs)
          irq trap_code tval) as [[trap_mode trap_pc] trap_csr]. reflexivity. }
      unfold htrap. rewrite Htrap_cache. exact Hcoherent_fetch. }
  exists sys_final, htrap, (mkHartMacroObservation (HTrap false code target) (fetch_txns ++ data_trace)).
  split; [exact Hmemory|]. split; [exact Hnext_boundary|].
  split.
  - split; [right; exists sys; exact Hsource|].
    destruct Hclock as [[Hsilent _ _] _]. exact Hsilent.
  - now rewrite Hexit, Hwaiting.
Qed.

Theorem scalar_exact_board_source_raw_integer_translated_misaligned_sig_load_total_matcher
    initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_integer_translated_misaligned_sig_load_total_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_integer_translated_misaligned_sig_load_total_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
