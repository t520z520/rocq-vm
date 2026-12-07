(** * Replay a retired timer LOAD from the instruction recorded by Sail *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule BoardMmioTrace
  ScalarAccessLoadRawDecode ScalarAccessSourceBoardMacro ScalarAccessPointerMask
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockSchedule ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaRetiredBaseFetch ScalarAccessBoardExactPmaTimerLoad
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaMixedPendingInterruptReplay.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_reachable_observed_timer_load_round `{FloatOps}
    timer initial_ram disk sectors sys h s step_no waiting final final_mem trace info rd rs delta :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let raw := ST.instr_info_instbits info in
  let addr := scalar_board_clint_timer_address timer in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  let value := scalar_board_clint_timer_value timer (sys_clint sys) in
  let timer_txn := (BusLoad addr W8 RData, BusOk value) in
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s (board_memory sys)
    waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) waiting trace HRetired ->
  sail_macro_observation handle step_no false initial s (board_memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = false ->
  bv_extract 0 7 raw = Z_to_bv 7 0x03 ->
  decode32 raw = Some (I_Load W8 true rd rs delta) ->
  bv_add (read_xreg h rs) delta = addr ->
  eff = PrivM ->
  pmp_check (csr_pmp cs) eff addr W8 AccLoad = true ->
  exists fetch_txns sys' h',
    board_mmio_trace board (fetch_txns ++ [timer_txn]) = [timer_txn] /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (bus_route_step board (MasterHart 0))
      h sys (mkHartMacroObservation HRetired (fetch_txns ++ [timer_txn])) h' sys /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' final /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    final_mem = board_memory sys'.
Proof.
  intros initial raw addr cs eff value timer_txn Hboundary Hactual Hretired Htyped
    Hcompressed Hop Hdecode Hva Hmachine Hallowed.
  pose proof Hboundary as ((Hreach & Hcoherent & Hrelated) & Hpmm).
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches initial_ram disk sectors
    sys h s step_no waiting final final_mem trace info raw (conj Hreach (conj Hcoherent Hrelated))
    Hactual Hretired Htyped Hcompressed eq_refl)
    as (Hwait & fetch_txns & tlb & ic & fetched & t_fetch & Hmatching & _).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final final_mem trace
    Hrelated Hwait Hactual Hretired) as Hnone.
  destruct (scalar_load_raw_decode raw W8 true rd rs delta Hop Hdecode) as (imm & Hraw & -> & _).
  rewrite Hraw in Hmatching.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hrelated)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _).
  assert (Heff : scalar_pmm_disabled s eff) by now rewrite Hmachine.
  destruct (scalar_exact_board_timer_load_from_matched_fetch_with_controls timer sys h s step_no imm rs rd
    tlb ic fetch_txns fetched t_fetch Hrelated Hwait Hnone Hmatching Hcoherent Hva Hmachine Hstatus Hpaging
    Hsatp Heff Hlegal Hallowed)
    as (expected & expected_trace & Hmmio & Hsource & Hrun & _ & Hclock & Hnext & Hcache & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
    as (_ & Hend & Hmemory & _).
  subst expected.
  exists fetch_txns. do 2 eexists.
  split; [exact Hmmio|].
  split; [exact Hsource|]. split; [exact Hclock|]. split; [|exact Hmemory].
  split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm)].
  split.
  - destruct Hclock as [[Hschedule _ _] _].
    eapply rt_trans; [exact Hreach|]. now apply scalar_exact_board_silent_steps_reachable.
  - exact (conj Hcache Hnext).
Qed.

Definition scalar_exact_board_observed_timer_load_input `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info timer rd rs delta,
      let raw := ST.instr_info_instbits info in
      let addr := scalar_board_clint_timer_address timer in
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccLoad in
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      bv_extract 0 7 raw = Z_to_bv 7 0x03 /\
      decode32 raw = Some (I_Load W8 true rd rs delta) /\
      bv_add (read_xreg h rs) delta = addr /\
      eff = PrivM /\
      pmp_check (csr_pmp cs) eff addr W8 AccLoad = true.

Theorem scalar_exact_board_observed_timer_load_input_matcher `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_actual_macro_matcher initial_ram disk sectors
    (scalar_exact_board_observed_timer_load_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & timer & rd & rs & delta & Htyped & Hcompressed & Hop & Hdecode &
      Hva & Hmachine & Hallowed).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  assert (Hretired : sail_macro_observes_hart_outcome handle (input_step_no i) false
      s (board_memory sys) waiting trace HRetired).
  { unfold sail_macro_observes_hart_outcome.
    change (ST.register_lookup (ST.R_HartState ST.hart_state) s = ST.HART_ACTIVE tt) in Hactive.
    rewrite Hactive.
    exists (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting
      (ST.Step_Execute (ST.Retire_Success tt, info))).
    exact (conj Htyped eq_refl). }
  destruct (scalar_exact_board_reachable_observed_timer_load_round timer initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info rd rs delta Hboundary Hrun Hretired
    ltac:(now rewrite Hactive) Hcompressed Hop Hdecode Hva Hmachine Hallowed)
    as (fetch_txns & sys' & h' & _ & _ & [[Hsteps _ _] _] & Hnext & Hmem).
  exists sys', h'. exact (conj Hsteps (conj Hnext Hmem)).
Qed.
