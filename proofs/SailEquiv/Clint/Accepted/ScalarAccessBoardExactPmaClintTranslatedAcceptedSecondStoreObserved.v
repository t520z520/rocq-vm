(** * Observed retirement with two ordered translated CLINT word stores *)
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
  ScalarAccessBoardExactPmaClintTranslatedAlignedStoreRound.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaRetiredBaseFetch ScalarAccessBoardExactPmaBareDeviceStoreWidth
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondStoreRound.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTimerOutcome
  ScalarAccessBoardExactPmaDataOutcomeSchedule.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_clint_translated_accepted_two_store_words_input `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info rs1 rs2 (imm : bv 12),
      let raw := encode_store W8 imm rs1 rs2 in
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccStore in
      let va := bv_add (read_xreg h rs1) (sext64 imm) in
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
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
          scalar_uniform_width pa 4%nat = W4 /\
          scalar_clint_window pa 4 /\
          ~ scalar_clint_native_register_rejected pa W4 /\
          pmp_check (csr_pmp cs) eff pa W4 AccStore = true /\
          translation_active cs eff = true /\
          translate_addr_direct cfg cs tlb_mid (hart_priv h) AccStore (fst second) walk_high
            (TransOk pa_high tlb') /\
          scalar_clint_window pa_high 4 /\
          ~ scalar_clint_native_register_rejected pa_high W4 /\
          pmp_check (csr_pmp cs) eff pa_high W4 AccStore = true /\
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low
            (sys_ram sys) (sys_ram sys) /\
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high
            (sys_ram sys) (sys_ram sys)).

Theorem scalar_exact_board_observed_clint_translated_accepted_two_store_words
    `{FloatOps} initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_clint_translated_accepted_two_store_words_input
    initial_ram disk sectors i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' observation txn txn_high written committed,
    final_mem = board_memory sys' /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    scalar_exact_board_source_labelled_round sys h observation sys' h' /\
    scalar_exact_board_timer_effect sys txn written /\
    scalar_exact_board_timer_effect written txn_high committed /\
    sys' = scalar_source_board_tick (scalar_source_board h' committed (sys_ram sys)) /\
    board_mmio_trace board (macro_bus_trace observation) = [txn; txn_high] /\
    macro_boundary_outcome observation = HRetired /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace HRetired /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' h' final.
Proof.
  intros Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & rs1 & rs2 & imm & Htyped & Hcompressed & Hraw & Halign & Htranslated).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  assert (Hretired : sail_macro_observes_hart_outcome handle (input_step_no i) false
    s (board_memory sys) waiting trace HRetired).
  { unfold sail_macro_observes_hart_outcome. rewrite Hactive.
    eexists. exact (conj Htyped eq_refl). }
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  set (raw := ST.instr_info_instbits info) in *.
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info raw (proj1 Hboundary)
    Hrun Hretired ltac:(now rewrite Hactive) Hcompressed eq_refl)
    as (Hwait & fetch_txns & tlb & ic & fetched & t_fetch & Hmatching & _).
  rewrite Hraw in Hmatching.
  destruct (Htranslated fetch_txns tlb ic fetched t_fetch Hmatching)
    as (pa & pa_high & tlb_mid & tlb' & walk_low & walk_high & second & Hplan & Htranslation &
      Hwidth & Hwindow & Haccept & Hallow & Hactive_paging & Hhigh & Hwindow_high &
      Haccept_high & Hallow_high & Hwalk_low & Hwalk_high).
  destruct Hboundary as ((Hreach & Hcoherent & Hexact) & Hpmm_machine).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hexact)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & _ & _ & _ & _ & Hpmm).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i) waiting
    final final_mem trace Hexact Hwait Hrun Hretired) as Hnone.
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccStore).
  set (va := bv_add (read_xreg h rs1) (sext64 imm)).
  set (source := read_xreg h rs2).
  set (payload := le_bytes_to_word64 (firstn 4 (firstn 4 (word_to_le_bytes W8 source)))).
  set (payload_high := le_bytes_to_word64 (firstn 4 (firstn 4 (skipn 4 (word_to_le_bytes W8 source))))).
  set (txn := (BusStore pa W4 payload, BusOk (Z_to_bv 64 0))).
  set (txn_high := (BusStore pa_high W4 payload_high, BusOk (Z_to_bv 64 0))).
  set (written := ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge.scalar_clint_accepted_low_written
    sys payload).
  set (data_trace := walk_low ++ txn :: walk_high ++ [txn_high]).
  set (h' := retire_to (set_sbuf (set_icache (set_tlb h tlb') ic) []) (bv_add_Z (hart_pc h) 4)).
  assert (Heff : scalar_pmm_disabled s eff).
  { apply Hpmm. intros _. exact Hpmm_machine. }
  destruct (scalar_exact_board_clint_translated_accepted_two_store_words_from_fetch
    sys h s (input_step_no i) imm rs1 rs2 tlb ic fetch_txns fetched t_fetch va pa pa_high second walk_low walk_high tlb_mid tlb'
    Hexact Hwait Hnone Hmatching Hcoherent eq_refl Hstatus Hpaging Hsatp Heff Hlegal
    Halign Hactive_paging Hplan Htranslation Hwidth Hwindow Haccept Hallow Hhigh Hwindow_high
    Haccept_high Hallow_high Hwalk_low Hwalk_high)
    as (sys_written & expected & expected_trace & Hrom & Hram & Heffect_low & Heffect_high & Hmmio & Hsource & Hcanonical &
      Hobserved & Hclock & Hnext & Hcache & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hcanonical)
    as (Hwaiting & Hendpoint & Hmemory & Htrace).
  subst expected expected_trace.
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys_written (sys_ram sys))).
  assert (Hnext_boundary : scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final).
  { split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm_machine)].
    split.
    - eapply rt_trans; [exact Hreach|].
      destruct Hclock as [[Hschedule _ _] _].
      exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
    - exact (conj Hcache Hnext). }
  assert (Hmemory' : final_mem = board_memory sys').
  { rewrite Hmemory. unfold board_memory. change (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) =
      mkSailPhysicalMemory (sys_rom sys_written) (sys_ram sys)).
    now rewrite Hrom. }
  exists sys', h', (mkHartMacroObservation HRetired (fetch_txns ++ data_trace)),
    txn, txn_high, written, sys_written.
  split; [exact Hmemory'|]. split; [exact Hnext_boundary|].
  split.
  { split; [right; now exists sys_written|].
    destruct Hclock as [[Hschedule _ _] _]. exact Hschedule. }
  split; [exact Heffect_low|]. split; [exact Heffect_high|].
  split; [reflexivity|]. split; [exact Hmmio|]. split; [reflexivity|].
  split; [now rewrite Hexit, Hwaiting|exact Hclock].
Qed.
