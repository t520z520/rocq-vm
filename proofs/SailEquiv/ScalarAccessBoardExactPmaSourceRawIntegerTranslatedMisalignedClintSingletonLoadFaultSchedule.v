(** Source replay for a misaligned integer LD translated to a singleton CLINT fragment. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps Decode PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus BoundaryOutcomeAgreement SeqMacroOutcome MacroSchedule
  MemComposition
  ScalarAccessFpLoadExecution ScalarAccessPointerMask ScalarAccessBoardExactPmaRawFpLoadVirtualFault
  ScalarAccessBoardExactPmaKnownSourceFetchMatch ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaFetchCoherence ICacheBoundary ScalarAccessBoardMachinePmmFramedChain
  ClockBridge IrqEquivUpdateFull
  ScalarAccessSourceRamTrace BoardMmioTrace ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStore ScalarAccessBoardRamPma
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaTranslatedFpLoadAccessFaultRound
  ScalarAccessRawFpMemoryEncoding ScalarAccessBoardExactPmaBareMisalignedSigLoadFaultBody
  ScalarAccessBoardExactPmaTranslatedMisalignedClintLoadFaultBody
  ScalarAccessBoardExactPmaClintTranslatedMisalignedLoad ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultSource ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultRound ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaBoundary.

Open Scope Z_scope.
Import ListNotations.

#[local] Existing Instance SailFloatOps.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_integer_translated_misaligned_clint_singleton_load_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists raw fetch_txns tlb ic walk pa tlb_data,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    raw = encode_load W8 true (bv_extract 20 12 raw) (bv_extract 15 5 raw) (bv_extract 7 5 raw) /\
    let rs := bv_extract 15 5 raw in
    let imm := bv_extract 20 12 raw in
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccLoad in
    is_aligned va W8 = false /\
    translation_active cs eff = true /\
    scalar_virtual_ranges true va W8 = [(va, width_bytes W8)] /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) /\
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
    scalar_clint_window pa 8.

Definition scalar_exact_board_source_raw_integer_translated_misaligned_clint_singleton_load_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h, R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_integer_translated_misaligned_clint_singleton_load_fault_case sys h.

Theorem scalar_exact_board_source_raw_integer_translated_misaligned_clint_singleton_load_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_translated_misaligned_clint_singleton_load_fault_case sys h ->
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
  destruct Hcase as (Hwait & Hnone & raw & fetch_txns & tlb & ic & walk & pa & tlb_data
    & Hfetch & Hfetch_bus & Hraw_encoding & Halign & Hactive & Hplan & Htranslation & Hwalk & Hwindow).
  set (rs := bv_extract 15 5 raw).
  set (imm := bv_extract 20 12 raw).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccLoad).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule sys h s fetch_txns raw tlb ic
    (sys_ram sys) Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned_pc Hfetch Hfetch_bus)
    as (_ & fetched & t_fetch & Hfetch_safe & Hmatch).
  set (h_read := set_icache (set_tlb h tlb) ic).
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  assert (Hstart : bv_unsigned pa < 0x020C0000).
  { unfold scalar_clint_window in Hwindow. lia. }
  assert (Hend : 0x02000000 < bv_unsigned pa + width_bytes_Z W8).
  { unfold scalar_clint_window in Hwindow. cbv [width_bytes_Z width_bytes]. lia. }
  pose proof (scalar_exact_board_data_walk_routes cs priv tlb
    tlb_data va pa AccLoad walk sys Hsingle Htranslation Hwalk) as Hwalk_route.
  destruct (scalar_exact_board_clint_translated_misaligned_load_fault
    va pa W8 cs priv tlb tlb_data walk sys sys
    Hstart Hend Halign Hactive Hplan Htranslation Hwalk_route)
    as (pa_fault & suffix & Hload & _ & Hwhole & Htrace_clint).
  set (fault := scalar_fault_address va pa pa_fault).
  pose proof (@scalar_exact_board_translated_misaligned_clint_load_fault_body SailFloatOps
    h_read sys va pa pa_fault walk tlb_data suffix Halign Hactive Hplan
    Htranslation Hwalk Hwindow Htrace_clint Hload Hwhole Hpaging Hsatp Hlegal) as Hbody.
  change (scalar_exact_board_translated_load_access_fault_body sys h_read va fault W8 tlb_data
    (fun data devices => data = walk ++ suffix /\ devices = suffix)) in Hbody.
  unfold h_read, va, rs, imm in Hbody.
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { apply Hpmm. intros _. exact HpmmM. }
  set (code := exception_code ExcLoadAccessFault).
  set (htrap := apply_trap (set_icache (set_tlb h tlb_data) ic) false code fault).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  assert (Hencoded : scalar_exact_board_fetch_match h
      (sample_retirement_state (sail_mip_before_callback s)) (sys_rom sys) (sys_ram sys) fetch_txns
      (FetchOk 4 (encode_load W8 true (bv_extract 20 12 raw) (bv_extract 15 5 raw) (bv_extract 7 5 raw))
        (decode32 (encode_load W8 true (bv_extract 20 12 raw) (bv_extract 15 5 raw) (bv_extract 7 5 raw))) tlb ic)
      (ST.F_Base (encode_load W8 true (bv_extract 20 12 raw) (bv_extract 15 5 raw) (bv_extract 7 5 raw)))
      tlb fetched t_fetch).
  { rewrite Hraw_encoding in Hmatch. exact Hmatch. }
  destruct (scalar_exact_board_translated_load_access_fault_from_fetch
    sys h s (input_step_no i) true (bv_extract 20 12 raw) (bv_extract 15 5 raw)
    (bv_extract 7 5 raw) W8 tlb ic tlb_data fetch_txns fetched t_fetch fault _
    ltac:(intros; reflexivity) Hboundary Hwait Hnone Hfetch_safe Hencoded Hpaging Hsatp Hstatus Hlegal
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
      change (clos_refl_trans SysState
        (fun before after => sys_step ScalarAccessBoardExactPmaFetchFaultSchedule.board before EvSilent after)
        sys sys_final) in Hschedule.
      exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hschedule).
    - split; [|exact Hnext].
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache htrap)).
      assert (Htrap_cache : forall hs irq trap_code tval,
          hart_icache (apply_trap hs irq trap_code tval) = hart_icache hs).
      { intros hs irq trap_code tval. unfold apply_trap.
        destruct (take_trap (hart_csr hs) (hart_priv hs) (hart_pc hs)
          irq trap_code tval) as [[trap_mode trap_pc] trap_csr]. reflexivity. }
      unfold htrap. rewrite Htrap_cache. exact Hcoherent_fetch. }
  exists sys_final, htrap, (mkHartMacroObservation (HTrap false code fault) (fetch_txns ++ data_trace)).
  split; [exact Hmemory|]. split; [exact Hnext_boundary|].
  split.
  - split; [right; exists sys; exact Hsource|].
    destruct Hclock as [[Hsilent _ _] _]. exact Hsilent.
  - now rewrite Hexit, Hwaiting.
Qed.

Theorem scalar_exact_board_source_raw_integer_translated_misaligned_clint_singleton_load_fault_matcher
    initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_integer_translated_misaligned_clint_singleton_load_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_integer_translated_misaligned_clint_singleton_load_fault_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
