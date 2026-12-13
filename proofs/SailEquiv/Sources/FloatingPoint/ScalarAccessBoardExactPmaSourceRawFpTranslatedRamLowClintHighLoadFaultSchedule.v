(** Source replay for a raw FLD split across RAM and CLINT, faulting in the high word. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps Decode PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus BoundaryOutcomeAgreement SeqMacroOutcome MacroSchedule
  ScalarAccessFpLoadExecution ScalarAccessPointerMask ScalarAccessBoardExactPmaRawFpLoadVirtualFault
  ScalarAccessBoardExactPmaKnownSourceFetchMatch ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaFetchCoherence ICacheBoundary ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessSourceRamTrace BoardMmioTrace ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStore ScalarAccessBoardRamPma
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaTranslatedFpLoadAccessFaultRound
  ScalarAccessRawFpMemoryEncoding ScalarAccessBoardExactPmaTranslatedAlignedClintLoadFaultBody ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody ScalarAccessBoardExactPmaTranslatedRamLowClintHighLoadFaultFromWalk ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAlignedLoadDeviceVirtual
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaBoundary.

Open Scope Z_scope.
Import ListNotations.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_fp_translated_ram_low_clint_high_load_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists raw fetch_txns tlb ic pa_low tlb_mid pa_high tlb_data walk_low walk_high second,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    bv_extract 0 7 raw = Z_to_bv 7 0x07 /\
    bv_extract 12 3 raw = scalar_fp_mem_funct3 Fp64 /\
    let rs := bv_extract 15 5 raw in
    let imm := bv_extract 20 12 raw in
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccLoad in
    is_aligned va W8 = false /\
    translation_active cs eff = true /\
    scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) /\
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_low 4 pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low 4 = true /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    translate_addr_direct cfg cs tlb_mid priv AccLoad (fst second) walk_high (TransOk pa_high tlb_data) /\
    scalar_clint_window pa_high 4 /\
    (pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true ->
      scalar_clint_native_register_rejected pa_high W4) /\
    bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys) /\
    bus_txns_step (bus_route_step board (MasterHart 0)) walk_high sys sys.

Definition scalar_exact_board_source_raw_fp_translated_ram_low_clint_high_load_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h, R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_fp_translated_ram_low_clint_high_load_fault_case sys h.

Theorem scalar_exact_board_source_raw_fp_translated_ram_low_clint_high_load_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_raw_fp_translated_ram_low_clint_high_load_fault_case sys h ->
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
  destruct Hcase as (Hwait & Hnone & Hfp & raw & fetch_txns & tlb & ic & pa_low & tlb_mid & pa_high & tlb_data & walk_low & walk_high & second
    & Hfetch & Hfetch_bus & Hopcode & Hwidth & Halign & Hactive & Hplan & Htranslation_low
    & Hallow_low & Hrange_low & Hwalk_low & Htranslation_high & Hwindow_high & Hreject_high
    & Hwalk_high & Hroute_high).
  set (rs := bv_extract 15 5 raw).
  set (imm := bv_extract 20 12 raw).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (fault_va := fst second).
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccLoad).
  set (w := W8).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule sys h s fetch_txns raw tlb ic
    (sys_ram sys) Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned_pc Hfetch Hfetch_bus)
    as (_ & fetched & t_fetch & Hfetch_safe & Hmatch).
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  set (h_read := set_icache (set_tlb h tlb) ic).
  set (suffix := if pmp_check (csr_pmp cs) eff pa_high W4 AccLoad
    then [scalar_clint_window_load_fault_txn pa_high W4] else []).
  set (matches := fun data devices => exists reads_low,
    data = (walk_low ++ reads_low) ++ (walk_high ++ suffix) /\ devices = suffix).
  assert (Hbody : scalar_exact_board_translated_load_access_fault_body sys h_read va fault_va W8 tlb_data matches).
  { intros entry Hhart Hcache Hhartid Hclint Hcontrols.
    pose proof (ScalarAccessBoardExactPmaTranslationReflect.scalar_exact_board_sv39_pma _ _ Hcontrols) as Hregions.
    pose proof (ScalarAccessBoardExactPmaTranslationReflect.scalar_exact_board_sv39_htif _ _ Hcontrols) as Hhtif.
    pose proof (ScalarAccessBoardExactPmaTranslationReflect.scalar_exact_board_sv39_ukte _ _ Hcontrols) as Hukte.
    pose proof (ScalarAccessBoardExactPmaTranslationReflect.scalar_exact_board_sv39_sse _ _ Hcontrols) as Hsse.
    pose proof (ScalarAccessBoardExactPmaTranslationReflect.scalar_exact_board_sv39_pbmte _ _ Hcontrols) as Hpbmt.
    destruct (scalar_exact_board_translated_ram_low_clint_high_load_fault_from_walks
      h_read sys entry va pa_low pa_high second walk_low walk_high tlb_mid tlb_data
      Halign Hactive Hplan Htranslation_low Hallow_low Hrange_low Hsingle
      Htranslation_high Hwindow_high Hreject_high Hwalk_low Hwalk_high Hroute_high
      Hhart Hcache Hpaging Hsatp Hhartid Hclint Hregions Hhtif (fun _ => Hukte) Hsse Hpbmt Hlegal)
      as (mid & high & tlo & thi & tr & reads_low & Htlow & Hthigh & Hptwlo & Hptwhi & Hbodyrun & Hsource & Hbus & Hdevices & Hhigh & Hcache_high & Hframe).
    exists high, ((walk_low ++ reads_low) ++ (walk_high ++ suffix)), suffix, tr.
    split; [exists reads_low; split; reflexivity|].
    unfold fault_va.
    split; [exact Hbodyrun|].
    split; [exact Hsource|].
    split; [exact Hbus|].
    split; [exact Hdevices|].
    split; [exact Hhigh|].
    split; [exact Hcache_high|exact Hframe]. }
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { apply Hpmm. intros _. exact HpmmM. }
  set (code := exception_code ExcLoadAccessFault).
  set (htrap := apply_trap (set_icache (set_tlb h tlb_data) ic) false code fault_va).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  destruct (@scalar_exact_board_translated_fp_load_access_fault_from_fetch SailFloatOps
    sys h s (input_step_no i) raw Fp64 tlb ic tlb_data fetch_txns fetched t_fetch fault_va matches
    Hopcode Hwidth Hfp Hboundary Hwait Hnone Hfetch_safe Hmatch Hpaging Hsatp Hstatus Hlegal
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
  exists sys_final, htrap, (mkHartMacroObservation (HTrap false code fault_va) (fetch_txns ++ data_trace)).
  split; [exact Hmemory|]. split; [exact Hnext_boundary|].
  split.
  - split; [right; exists sys; exact Hsource|].
    destruct Hclock as [[Hsilent _ _] _]. exact Hsilent.
  - now rewrite Hexit, Hwaiting.
Qed.

Theorem scalar_exact_board_source_raw_fp_translated_ram_low_clint_high_load_fault_matcher
    initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_translated_ram_low_clint_high_load_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_fp_translated_ram_low_clint_high_load_fault_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
