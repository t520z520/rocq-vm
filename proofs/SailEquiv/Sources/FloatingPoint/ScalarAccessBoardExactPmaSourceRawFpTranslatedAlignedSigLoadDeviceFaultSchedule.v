(** Source replay for a raw aligned FLW/FLD translated into a SIG device rejection. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps Decode PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus BoundaryOutcomeAgreement SeqMacroOutcome MacroSchedule
  ScalarAccessFpLoadExecution ScalarAccessBoardExactPmaRawFpLoadVirtualFault
  ScalarAccessBoardExactPmaKnownSourceFetchMatch ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaFetchCoherence ICacheBoundary ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessPointerMask
  ScalarAccessSourceRamTrace BoardMmioTrace ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStore ScalarAccessBoardRamPma
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaTranslatedFpLoadAccessFaultRound
  ScalarAccessRawFpMemoryEncoding ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultBody
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultSource
  ScalarAccessBoardExactPmaMmioTraceReplay ScalarAccessBoardExactPmaBoundary.

Open Scope Z_scope.
Import ListNotations.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_fp_translated_aligned_sig_load_device_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists raw fetch_txns tlb ic fmt pa tlb_data walk,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    bv_extract 0 7 raw = Z_to_bv 7 0x07 /\
    bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt /\
    let rs := bv_extract 15 5 raw in
    let imm := bv_extract 20 12 raw in
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccLoad in
    let w := scalar_fp_access_width fmt in
    is_aligned va w = true /\
    translation_active cs eff = true /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) /\
    range_contains sail_sig_base sail_sig_size pa w = true /\
    scalar_sig_load_register_rejected pa w /\
    pmp_check (csr_pmp cs) eff pa w AccLoad = true /\
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys).

Definition scalar_exact_board_source_raw_fp_translated_aligned_sig_load_device_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h, R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_fp_translated_aligned_sig_load_device_fault_case sys h.

Theorem scalar_exact_board_source_raw_fp_translated_aligned_sig_load_device_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> input_tick i = (fun _ => true) ->
  scalar_exact_board_source_raw_fp_translated_aligned_sig_load_device_fault_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' observation,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_mmio_trace_round SailFloatOps initial_ram disk sectors
      i sys h s waiting sys' h' final trace observation.
Proof.
  intros [(Hreach & Hcoherent & Hboundary) HpmmM] Hexit Htick Hcase Hrun.
  assert (Honce : macro_ticks_once i).
  { intro outcome_waiting. rewrite Htick. reflexivity. }
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Honce Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Haligned_pc & Hepc & Hsd & Hstatus_bits & Hvec & Hpmm).
  destruct Hcase as (Hwait & Hnone & Hfp & raw & fetch_txns & tlb & ic & fmt & pa & tlb_data & walk
    & Hfetch & Hfetch_bus & Hopcode & Hwidth & Halign & Hactive & Htranslation & Hrange & Hreject & Hallow & Hwalk).
  set (rs := bv_extract 15 5 raw).
  set (imm := bv_extract 20 12 raw).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccLoad).
  set (w := scalar_fp_access_width fmt).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule sys h s fetch_txns raw tlb ic
    (sys_ram sys) Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned_pc Hfetch Hfetch_bus)
    as (_ & fetched & t_fetch & Hfetch_safe & Hmatch).
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  set (postfetch := set_icache (set_tlb h tlb) ic).
  set (h_read := set_icache (set_tlb h tlb) ic).
  pose proof (scalar_exact_board_translated_aligned_sig_load_device_fault_body
    h_read sys va pa w walk tlb_data Halign Hrange Hreject Hactive Htranslation Hallow Hsingle Hwalk
    Hpaging Hsatp Hlegal) as Hbody.
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { apply Hpmm. intros _. exact HpmmM. }
  set (code := exception_code ExcLoadAccessFault).
  set (htrap := apply_trap (set_icache (set_tlb h tlb_data) ic) false code va).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  destruct (@scalar_exact_board_translated_fp_load_access_fault_from_fetch SailFloatOps
    sys h s (input_step_no i) raw fmt tlb ic tlb_data fetch_txns fetched t_fetch va _
    Hopcode Hwidth Hfp Hboundary Hwait Hnone Hfetch_safe Hmatch Hpaging Hsatp Hstatus Hlegal
    Heffective_pmm Hbody Hepc Hsd (fun _ => Hstatus_bits) (Hvec code))
    as (expected & expected_trace & data_trace & devices & (Hdata & Hdevices) & Hprojection
      & Hsource & Hcanonical & Hobserved & Hclock & Hnext & Hcontrols).
  rewrite Hexit, Htick in Hrun.
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hcanonical)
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
  assert (Hfetch_requests : scalar_ram_macro_requests board fetch_txns)
    by (eapply scalar_successful_ram_transactions_routable; eassumption).
  assert (Hfetch_range : Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) fetch_txns).
  { eapply Forall_impl; [|exact Hfetch_requests]. intros t Hreq. exact (proj1 Hreq). }
  pose proof (sail_board_ram_traffic_projects_empty 0x80000000 fetch_txns Hfetch_range) as Hfetch_mmio.
  change (board_mmio_trace board fetch_txns = []) in Hfetch_mmio.
  assert (Hmmio : board_mmio_trace board (fetch_txns ++ data_trace) = devices).
  { rewrite (board_mmio_trace_app board fetch_txns data_trace), Hfetch_mmio. exact Hprojection. }
  exists sys_final, htrap, (mkHartMacroObservation (HTrap false code va) (fetch_txns ++ data_trace)).
  split; [exact Hmemory|]. split; [exact Hnext_boundary|].
  rewrite Hdevices in Hmmio.
  eapply ScalarMmioTraceLoadFaultWithTval with (prefix := []) (fault := pa) (width := w) (tval := va).
  - exact Hsource.
  - constructor.
  - exact Hmmio.
  - reflexivity.
  - now rewrite Hexit, Hwaiting.
  - exact Hclock.
Qed.

Theorem scalar_exact_board_source_raw_fp_translated_aligned_sig_load_device_fault_matcher
    initial_ram disk sectors :
  @scalar_exact_board_mmio_trace_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_translated_aligned_sig_load_device_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_fp_translated_aligned_sig_load_device_fault_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.

Theorem scalar_exact_board_source_raw_fp_translated_aligned_sig_load_device_fault_source_matcher
    initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_translated_aligned_sig_load_device_fault_input.
Proof.
  apply scalar_exact_board_source_labelled_matcher_from_mmio.
  exact (scalar_exact_board_source_raw_fp_translated_aligned_sig_load_device_fault_matcher
    initial_ram disk sectors).
Qed.
