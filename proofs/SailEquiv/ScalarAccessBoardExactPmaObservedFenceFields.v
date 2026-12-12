(** * Replay a typed FENCE with arbitrary ignored register fields *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  HartStateEquiv PCBridge ScalarAccessBoardFenceI ScalarAccessBoardFenceRw ScalarAccessBoardDispatchFence
  ScalarAccessSourceBoardMacro ScalarAccessBoardControls ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardClockSchedule ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaOrdinaryFence ScalarAccessBoardFenceModesDecode ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaMixedPendingInterruptReplay ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaMixedCompressedOutcomeReplay ScalarAccessBoardFenceModeFieldsGeneratedDecode
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessExactBoardRamSourceMatcher.
From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardFenceRw ScalarAccessBoardFenceIorw SailRun.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_reachable_observed_fence_fields_round `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let raw := ST.instr_info_instbits info in
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s (board_memory sys)
    waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) waiting trace HRetired ->
  sail_macro_observation handle step_no false initial s (board_memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = false ->
  (exists mode pred succ rs rd, raw = scalar_fence_modes_fields_word mode pred succ rs rd) ->
  waiting = false /\
  exists fetch_txns tlb ic,
    let h' := set_sbuf (retire_to (set_icache (set_tlb h tlb) ic) (bv_add_Z (hart_pc h) 4)) [] in
    let sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) in
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation HRetired fetch_txns) h' (sys_ram sys) /\
    hart_icache h' = ic /\
    sail_pc final = bv_add_Z (hart_pc h) 4 /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' final /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    final_mem = board_memory sys' /\ scalar_board_controls_preserved s final.
Proof.
  intros initial raw Hboundary Hactual Hretired Htyped Hcompressed (mode & pred & succ & rs & rd & Hword).
  pose proof Hboundary as ((Hreach & Hcoherent & Hrelated) & Hpmm).
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches initial_ram disk sectors
    sys h s step_no waiting final final_mem trace info raw (conj Hreach (conj Hcoherent Hrelated))
    Hactual Hretired Htyped Hcompressed eq_refl)
    as (Hwait & fetch_txns & tlb & ic & fetched & t_fetch & Hmatching & Htrace).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final final_mem trace
    Hrelated Hwait Hactual Hretired) as Hnone.
  pose proof (scalar_fence_modes_fields_source_decode mode pred succ rs rd) as Hsource_decode.
  pose proof (scalar_fence_modes_fields_generated_decode mode pred succ rs rd) as Hsail_decode.
  rewrite Hword, Hsource_decode in Hmatching.
  unfold scalar_fence_modes_fields_source in Hmatching.
  assert (Hbody : forall b state memory, exists run_trace,
      sail_run (sail_scalar_physical_effects b)
      (Sail.execute (scalar_fence_modes_fields_sail mode pred succ rs rd))
        (state, memory) Sail.RETIRE_SUCCESS (state, memory) run_trace).
  { intros b state memory. unfold scalar_fence_modes_fields_sail.
    destruct (bool_decide _).
    - eexists. apply sail_scalar_execute_fence_tso.
    - exact (sail_scalar_execute_ordinary_fence b state memory _ _ _ _ _). }
  destruct (scalar_exact_board_dispatch_fence_with_decoder
    (scalar_fence_modes_fields_word mode pred succ rs rd) mode pred succ _
    Hsail_decode Hbody sys h s step_no tlb ic fetch_txns fetched t_fetch
    Hrelated Hwait Hnone Hmatching Htrace Hcoherent)
    as (expected & expected_trace & Hsource & Hrun & _ & Hclock & Hnext & Hcache & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
    as (Hwaiting & Hend & Hmem & _).
  subst expected.
  split; [exact Hwaiting|].
  exists fetch_txns, tlb, ic.
  split; [exact Hsource|]. split; [reflexivity|].
  split.
  { symmetry. exact (R_hart_pc _ _ (scalar_exact_boundary_hart _ _ _ _ Hnext)). }
  split; [exact Hclock|]. split; [|exact (conj Hmem Hcontrols)].
  split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm)].
  split.
  - destruct Hclock as [[Hschedule _ _] _].
    eapply rt_trans; [exact Hreach|]. now apply scalar_exact_board_silent_steps_reachable.
  - exact (conj Hcache Hnext).
Qed.

Definition scalar_exact_board_observed_fence_fields_input i s (mem : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      exists mode pred succ rs rd,
        ST.instr_info_instbits info = scalar_fence_modes_fields_word mode pred succ rs rd.

Theorem scalar_exact_board_observed_fence_fields_ram_outcome_matcher `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors scalar_exact_board_observed_fence_fields_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & Htyped & Hcompressed & Hword).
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
  destruct (scalar_exact_board_reachable_observed_fence_fields_round initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info (conj Hinvariant Hpmm) Hrun Hretired
    ltac:(now rewrite Hactive) Hcompressed Hword)
    as (_ & txns & tlb & ic & Hsource & _ & _ & Hclock & Hnext & Hmem & Hcontrols).
  eexists _, _, (mkHartMacroObservation HRetired txns).
  split; [exact Hmem|]. constructor.
  - exact Hsource.
  - change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace HRetired). now rewrite Hexit.
  - exact Hclock.
  - exact (proj1 Hnext).
  - exact Hcontrols.
Qed.

Theorem scalar_exact_board_observed_fence_fields_input_matcher `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_actual_macro_matcher initial_ram disk sectors scalar_exact_board_observed_fence_fields_input.
Proof.
  exact (scalar_exact_board_actual_macro_matcher_of_ram_outcomes initial_ram disk sectors
    scalar_exact_board_observed_fence_fields_input
    (scalar_exact_board_observed_fence_fields_ram_outcome_matcher initial_ram disk sectors)).
Qed.

Theorem scalar_exact_board_observed_fence_fields_source_matcher `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors scalar_exact_board_observed_fence_fields_input.
Proof.
  apply scalar_exact_board_source_labelled_matcher_from_ram.
  apply scalar_exact_board_observed_fence_fields_ram_outcome_matcher.
Qed.
