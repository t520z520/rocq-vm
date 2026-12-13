(** * Observed replay of a store fault in its first translated CLINT fragment *)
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

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessRvcOrdinaryStoreDecode ScalarAccessBoardExactPmaObservedCompressedTrapFetch.
From Stdlib Require Import Relations.Relation_Operators.
From RocqVMProofs.SailEquiv Require Import PCBridge ClockBridge IrqEquivUpdateFull ICacheBoundary SailRunDeterminism
  ScalarAccessPointerMask ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardControls
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardMachinePmmFramedChain ScalarAccessTranslatedAlignment
  ScalarAccessBoardExactPmaClintApertureEdges ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaCompressedClintTranslatedAcceptedFirstStoreHighWordFaultRound
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaTimerOutcome
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintNarrowSplitStoreClassify ScalarAccessSourceGeometry.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_compressed_clint_translated_accepted_first_store_high_word_fault_input `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fault_priv context fault_pc,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      ST.instr_info_compressed info = true /\
      forall (half : word16), ST.instr_info_instbits info = bv_zero_extend 32 half ->
      let raw := zext32 half in
      let encoding := rvc_ordinary_store_encoding half in
      let rs1 := rvc_store_base encoding in
      let imm := rvc_store_offset encoding in
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccStore in
      let va := bv_add (read_xreg h rs1) (sext64 imm) in
      rvc_ordinary_store_bits half /\
      rvc_store_width encoding = W8 /\
      is_aligned va W8 = false /\
      (forall fetch_txns tlb ic fetched t_fetch,
        scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) fetch_txns (FetchOk 2 raw (decode16 half) tlb ic)
          (ST.F_RVC half) tlb fetched t_fetch ->
        exists pa pa_high tlb_mid tlb' walk_low walk_high second,
          scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
          translate_addr_direct cfg cs tlb (hart_priv h) AccStore va walk_low (TransOk pa tlb_mid) /\
          scalar_uniform_width pa 4%nat = W4 /\
          scalar_clint_window pa 4 /\
          ~ scalar_clint_native_register_rejected pa W4 /\
          pmp_check (csr_pmp cs) eff pa W4 AccStore = true /\
          translation_active cs eff = true /\
          translate_addr_direct cfg cs tlb_mid (hart_priv h) AccStore (fst second) walk_high (TransOk pa_high tlb') /\
          scalar_clint_window pa_high 4 /\
          (pmp_check (csr_pmp cs) eff pa_high W4 AccStore = true ->
            scalar_clint_native_register_rejected pa_high W4) /\
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low
            (sys_ram sys) (sys_ram sys) /\
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high
            (sys_ram sys) (sys_ram sys)).

Theorem scalar_exact_board_observed_compressed_clint_translated_accepted_first_store_high_word_fault
    `{FloatOps} initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_compressed_clint_translated_accepted_first_store_high_word_fault_input
    initial_ram disk sectors i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' observation txn written terminal fault,
    final_mem = board_memory sys' /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    scalar_exact_board_source_labelled_round sys h observation sys' h' /\
    scalar_exact_board_timer_effect sys txn written /\
    board_mmio_trace board (macro_bus_trace observation) = txn :: terminal /\
    macro_boundary_outcome observation = HTrap false (exception_code ExcStoreAccessFault) fault /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (HTrap false (exception_code ExcStoreAccessFault) fault) /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' h' final.

Proof.
  intros Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & fault_priv & context & fault_pc & Htyped & Hcompressed & Hroute_admit).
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
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace cause address
    (ST.Trap (fault_priv, context, fault_pc)) info (proj1 Hboundary) Hrun Hobserve
    ltac:(now rewrite Hactive) Hcompressed)
    as (Hwait & half & fetch_txns & tlb & ic & fetched & t_fetch & Hbits & Hmatching & _).
  destruct (Hroute_admit half Hbits) as (Hform & Hencoding_width & Halign & Htranslated).
  set (encoding := rvc_ordinary_store_encoding half) in *.
  set (rs1 := rvc_store_base encoding) in *.
  set (rs2 := rvc_store_data_register encoding) in *.
  set (imm := rvc_store_offset encoding) in *.
  destruct (Htranslated fetch_txns tlb ic fetched t_fetch Hmatching)
    as (pa & pa_high & tlb_mid & tlb' & walk_low & walk_high & second & Hplan & Htranslation &
      Hwidth & Hrange & Haccept & Hallow & Hactive_paging & Hhigh &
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
  set (payload := le_bytes_to_word64 (firstn 4 (firstn 4 (word_to_le_bytes W8 (read_xreg h rs2))))).
  set (txn := (BusStore pa W4 payload, BusOk (Z_to_bv 64 0))).
  set (written := ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge.scalar_clint_accepted_low_written sys payload).
  set (payload_high := le_bytes_to_word64
    (firstn 4 (firstn 4 (skipn 4 (word_to_le_bytes W8 (read_xreg h rs2)))))).
  set (allowed_high := pmp_check (csr_pmp cs) eff pa_high W4 AccStore).
  set (suffix := if allowed_high then [(BusStore pa_high W4 payload_high, BusFault)] else []).
  set (terminal := if allowed_high
    then [(BusStore pa_high W4 (mmio_store_word W4 payload_high), BusFault)] else []).
  set (data_trace := walk_low ++ txn :: walk_high ++ suffix).
  set (htrap := apply_trap (set_icache (set_tlb h tlb') ic) false code fault).
  set (sys' := scalar_source_board_tick (scalar_source_board htrap written (sys_ram sys))).
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { apply Hpmm. intros _. exact Hpmm_machine. }
  destruct (scalar_exact_board_compressed_clint_translated_accepted_first_store_high_word_fault_from_fetch
    sys h s (input_step_no i) half tlb ic pa tlb' fetch_txns walk_low walk_high second pa_high tlb_mid fetched t_fetch
    Hexact Hwait Hnone Hfetch_ok Hform Hencoding_width Hmatching Hpaging Hsatp Hstatus Hlegal Heffective_pmm
    Halign Hactive_paging Hplan Htranslation Hwidth Hrange Haccept Hallow Hhigh Hrange_high Hreject_high Hwalk_low Hwalk_high
    Hepc Hsd (fun _ => Hstatus_bits) (Hvec code))
    as (expected & expected_trace & Heffect & Hprojection & Hsource & Hcanonical & Hobserved & Hclock & Hnext & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hcanonical)
    as (Hwaiting & Hendpoint & Hmemory & Htrace).
  subst expected expected_trace.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h (sys_ram sys)
    fetch_txns 2 (zext32 half) (decode16 half) tlb ic
    (sys_ram sys) (conj eq_refl (Z.le_refl 0x80000000)) Hcoherent Hsource_fetch Hfetch_bus)) as Hcoherent_fetch.
  assert (Hnext_boundary : scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' htrap final).
  { split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm_machine)].
    split.
    - eapply rt_trans; [exact Hreach|].
      destruct Hclock as [[Hschedule _ _] _].
      exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
    - split; [|exact Hnext].
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache htrap)).
      unfold htrap, apply_trap, take_trap. cbn beta zeta.
      destruct (negb _ && _)%bool; exact Hcoherent_fetch. }
  assert (Hfetch_requests : scalar_ram_macro_requests board fetch_txns)
    by (eapply scalar_successful_ram_transactions_routable; eassumption).
  assert (Hfetch_range : Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) fetch_txns).
  { eapply Forall_impl; [|exact Hfetch_requests]. intros t Hreq. exact (proj1 Hreq). }
  pose proof (sail_board_ram_traffic_projects_empty 0x80000000 fetch_txns Hfetch_range) as Hfetch_mmio.
  change (board_mmio_trace board fetch_txns = []) in Hfetch_mmio.
  assert (Hterminal : board_mmio_trace board suffix = terminal).
  { unfold suffix, terminal. destruct allowed_high; [|reflexivity].
    exact (scalar_exact_board_clint_singleton_store_projection pa_high W4 payload_high BusFault Hrange_high). }
  assert (Hmmio : board_mmio_trace board (fetch_txns ++ data_trace) = txn :: terminal).
  { rewrite board_mmio_trace_app, Hfetch_mmio. cbn [app].
    change (board_mmio_trace board data_trace = [txn] ++ board_mmio_trace board suffix) in Hprojection.
    now rewrite Hprojection, Hterminal. }
  exists sys', htrap, (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) fault) (fetch_txns ++ data_trace)),
    txn, written, terminal, fault.
  split.
  { change (final_mem = mkSailPhysicalMemory (sys_rom written) (sys_ram sys)). exact Hmemory. }
  split; [exact Hnext_boundary|].
  split.
  { split; [right; now exists written|].
    destruct Hclock as [[Hschedule _ _] _]. exact Hschedule. }
  split; [exact Heffect|]. split; [exact Hmmio|]. split; [reflexivity|].
  split; [now rewrite Hexit, Hwaiting|exact Hclock].
Qed.
