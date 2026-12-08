(** * Observed replay of a committed RAM low word followed by a translated CLINT high-word fault *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  BoardMmioTrace ScalarAccessLoadRawDecode ScalarAccessSourceBoardMacro
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessActiveFetchInstructionBits ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaClintNarrowLoadFault ScalarAccessBoardExactPmaClintNarrowFaultRound.

From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import MemComposition ScalarAccessStoreRawDecode
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintNarrowWindowRound
  ScalarAccessBoardExactPmaClintAlignedStorePmpRound.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintAlignedRejectedStoreVirtual
  ScalarAccessBoardExactPmaClintNarrowWindowRound
  ScalarAccessBoardExactPmaClintAlignedRejectedStoreRound.

From Stdlib Require Import Relations.Relation_Operators.
From RocqVMProofs.SailEquiv Require Import PCBridge ClockBridge IrqEquivUpdateFull ICacheBoundary SailRunDeterminism
  ScalarAccessPointerMask ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardControls
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardMachinePmmFramedChain ScalarAccessTranslatedAlignment
  ScalarAccessBoardExactPmaClintApertureEdges ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaClintTranslatedSecondStoreFaultAfterRamRound
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaTimerOutcome
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintNarrowSplitStoreClassify ScalarAccessSourceGeometry.

From RocqVMProofs.SailEquiv Require Import RamChunks ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaRam.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_translated_ram_low_clint_high_store_fault_input `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fault_priv context fault_pc rs1 rs2 (imm : bv 12),
      let raw := encode_store W8 imm rs1 rs2 in
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccStore in
      let va := bv_add (read_xreg h rs1) (sext64 imm) in
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info = raw /\
      is_aligned va W8 = false /\
      (forall fetch_txns tlb ic fetched t_fetch,
        scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic)
          (ST.F_Base raw) tlb fetched t_fetch ->
        exists pa pa_high tlb_mid tlb' walk_low walk_high second,
          scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
          translate_addr_direct cfg cs tlb (hart_priv h) AccStore va walk_low (TransOk pa tlb_mid) /\
          scalar_first_denied (scalar_physical_checks cs eff AccStore pa 4 pma_ram_attrs) = None /\
          sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa 4 = true /\
          (forall addr byte, ic !! addr = Some byte ->
            bv_unsigned addr < bv_unsigned pa \/ bv_unsigned pa + 4 <= bv_unsigned addr) /\
          translation_active cs eff = true /\
          translate_addr_direct cfg cs tlb_mid (hart_priv h) AccStore (fst second) walk_high (TransOk pa_high tlb') /\
          scalar_clint_window pa_high 4 /\
          (pmp_check (csr_pmp cs) eff pa_high W4 AccStore = true ->
            scalar_clint_native_register_rejected pa_high W4) /\
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low
            (sys_ram sys) (sys_ram sys) /\
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high
            (mem_write_bytes (sys_ram sys) pa (firstn 4 (word_to_le_bytes W8 (read_xreg h rs2))))
            (mem_write_bytes (sys_ram sys) pa (firstn 4 (word_to_le_bytes W8 (read_xreg h rs2))))).

Theorem scalar_exact_board_observed_translated_ram_low_clint_high_store_fault
    `{FloatOps} initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_translated_ram_low_clint_high_store_fault_input
    initial_ram disk sectors i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' observation terminal fault ram_mid,
    final_mem = board_memory sys' /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    scalar_exact_board_source_labelled_round sys h observation sys' h' /\
    sys' = scalar_source_board_tick (scalar_source_board h' sys ram_mid) /\
    board_mmio_trace board (macro_bus_trace observation) = terminal /\
    macro_boundary_outcome observation = HTrap false (exception_code ExcStoreAccessFault) fault /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (HTrap false (exception_code ExcStoreAccessFault) fault) /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' h' final.

Proof.
  intros Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & fault_priv & context & fault_pc & rs1 & rs2 & imm &
      Htyped & Hcompressed & Hraw & Halign & Htranslated).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  set (trap := ST.ExceptionContext_trap context).
  set (cause := uint (Sail.exceptionType_bits_forwards trap)).
  set (address := Sail.tval (Sail.xtval_exception_value trap (ST.ExceptionContext_excinfo context))).
  assert (Hobserve : sail_macro_observes_hart_outcome handle (input_step_no i) false
    s (board_memory sys) waiting trace (HTrap false cause address)).
  { unfold sail_macro_observes_hart_outcome; rewrite Hactive.
    eexists. split; [exact Htyped|reflexivity]. }
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  set (raw := ST.instr_info_instbits info) in *.
  destruct (scalar_exact_board_reachable_observed_base_trap_fetch_matches initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace cause address fault_priv context fault_pc
    info raw (proj1 Hboundary) Hrun Hobserve ltac:(now rewrite Hactive) Hcompressed eq_refl)
    as (Hwait & fetch_txns & tlb & ic & fetched & t_fetch & Hmatching & _).
  rewrite Hraw in Hmatching.
  destruct (Htranslated fetch_txns tlb ic fetched t_fetch Hmatching)
    as (pa & pa_high & tlb_mid & tlb' & walk_low & walk_high & second & Hplan & Htranslation &
      Hallow_low & Hrange_low & Hdisjoint & Hactive_paging & Hhigh &
      Hrange_high & Hreject_high & Hwalk_low & Hwalk_high).
  destruct Hboundary as ((Hreach & Hcoherent & Hexact) & Hpmm_machine).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hexact)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & Hepc & Hsd & Hstatus_bits & Hvec & Hpmm).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s (input_step_no i) waiting
    final final_mem trace cause address Hexact Hwait Hrun Hobserve) as Hnone.
  pose proof Hmatching as (Hsource_fetch & Hfetch_bus & _ & _ & _ & _ & _).
  pose proof (scalar_exact_board_fetch_trace_success h (sys_ram sys) fetch_txns _ Hsource_fetch Hfetch_bus)
    as Hfetch_ok.
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccStore).
  set (va := bv_add (read_xreg h rs1) (sext64 imm)).
  set (code := exception_code ExcStoreAccessFault).
  set (fault := fst second).
  set (low_bytes := firstn 4 (word_to_le_bytes W8 (read_xreg h rs2))).
  set (buffer := sbuf_enqueue_bytes_aux pa low_bytes).
  set (ram_mid := mem_write_bytes (sys_ram sys) pa low_bytes).
  set (written := scalar_source_board_ram sys ram_mid).
  set (payload_high := le_bytes_to_word64
    (firstn 4 (firstn 4 (skipn 4 (word_to_le_bytes W8 (read_xreg h rs2)))))).
  set (allowed_high := pmp_check (csr_pmp cs) eff pa_high W4 AccStore).
  set (suffix := if allowed_high then [(BusStore pa_high W4 payload_high, BusFault)] else []).
  set (terminal := if allowed_high
    then [(BusStore pa_high W4 (mmio_store_word W4 payload_high), BusFault)] else []).
  set (data_trace := walk_low ++ scalar_drain_txns buffer ++ walk_high ++ suffix).
  set (htrap := apply_trap (set_icache (set_tlb h tlb') ic) false code fault).
  set (sys' := scalar_source_board_tick (scalar_source_board htrap sys ram_mid)).
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { apply Hpmm. intros _. exact Hpmm_machine. }
  destruct (scalar_exact_board_translated_ram_low_clint_high_store_fault_from_fetch
    sys h s (input_step_no i) imm rs1 rs2 tlb ic pa tlb' fetch_txns walk_low walk_high second pa_high tlb_mid fetched t_fetch
    Hexact Hwait Hnone Hfetch_ok Hmatching Hpaging Hsatp Hstatus Hlegal Heffective_pmm
    Halign Hactive_paging Hplan Htranslation Hallow_low Hrange_low Hhigh Hrange_high Hreject_high Hwalk_low Hwalk_high Hcoherent Hdisjoint
    Hepc Hsd (fun _ => Hstatus_bits) (Hvec code))
    as (expected & expected_trace & Hprojection & Hsource & Hcanonical & Hobserved & Hclock & Hnext & Hcontrols & Hcache).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hcanonical)
    as (Hwaiting & Hendpoint & Hmemory & Htrace).
  subst expected expected_trace.
  assert (Hnext_boundary : scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' htrap final).
  { split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm_machine)].
    split.
    - eapply rt_trans; [exact Hreach|].
      destruct Hclock as [[Hschedule _ _] _].
      exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
    - exact (conj Hcache Hnext). }
  assert (Hfetch_requests : scalar_ram_macro_requests board fetch_txns)
    by (eapply scalar_successful_ram_transactions_routable; eassumption).
  assert (Hfetch_range : Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) fetch_txns).
  { eapply Forall_impl; [|exact Hfetch_requests]. intros t Hreq. exact (proj1 Hreq). }
  pose proof (sail_board_ram_traffic_projects_empty 0x80000000 fetch_txns Hfetch_range) as Hfetch_mmio.
  change (board_mmio_trace board fetch_txns = []) in Hfetch_mmio.
  assert (Hterminal : board_mmio_trace board suffix = terminal).
  { unfold suffix, terminal. destruct allowed_high; [|reflexivity].
    exact (scalar_exact_board_clint_singleton_store_projection pa_high W4 payload_high BusFault Hrange_high). }
  assert (Hmmio : board_mmio_trace board (fetch_txns ++ data_trace) = terminal).
  { rewrite board_mmio_trace_app, Hfetch_mmio. cbn [app].
    change (board_mmio_trace board data_trace = board_mmio_trace board suffix) in Hprojection.
    now rewrite Hprojection, Hterminal. }
  exists sys', htrap, (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) fault) (fetch_txns ++ data_trace)),
    terminal, fault, ram_mid.
  split.
  { change (final_mem = mkSailPhysicalMemory (sys_rom sys) ram_mid). exact Hmemory. }
  split; [exact Hnext_boundary|].
  split.
  { split; [right; now exists written|].
    destruct Hclock as [[Hschedule _ _] _]. exact Hschedule. }
  split; [reflexivity|]. split; [exact Hmmio|]. split; [reflexivity|].
  split; [now rewrite Hexit, Hwaiting|exact Hclock].
Qed.
