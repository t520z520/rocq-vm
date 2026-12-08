(** * Replay all typed FENCE.I words and preserve the cache flush *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  HartStateEquiv PCBridge ICacheBoundary
  ScalarAccessSourceBoardMacro ScalarAccessBoardControls ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardClockSchedule ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaFence ScalarAccessBoardFenceIFieldsDecode
  ScalarAccessBoardFenceIEncoding ScalarAccessBoardFenceIGeneratedDecode ScalarAccessBoardFenceIDecodeComplete
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaMixedPendingInterruptReplay ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaMixedCompressedOutcomeReplay
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessExactBoardRamSourceMatcher.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_reachable_observed_fencei_raw_round `{FloatOps}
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
  decode32 raw = Some I_FenceI ->
  waiting = false /\
  exists fetch_txns tlb,
    let h' := set_sbuf (retire_to (set_icache (set_tlb h tlb) ∅) (bv_add_Z (hart_pc h) 4)) [] in
    let sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) in
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation HRetired fetch_txns) h' (sys_ram sys) /\
    hart_icache h' = ∅ /\
    sail_pc final = bv_add_Z (hart_pc h) 4 /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' final /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    final_mem = board_memory sys' /\ scalar_board_controls_preserved s final.
Proof.
  intros initial raw Hboundary Hactual Hretired Htyped Hcompressed Hdecode.
  set (imm := bv_extract 20 12 raw).
  set (rs := bv_extract 15 5 raw).
  set (rd := bv_extract 7 5 raw).
  pose proof (proj1 (scalar_fencei_source_decode_iff_fields raw) Hdecode) as Hword.
  change (raw = scalar_fencei_fields_word imm rs rd) in Hword.
  pose proof Hboundary as ((Hreach & Hcoherent & Hrelated) & Hpmm).
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches initial_ram disk sectors
    sys h s step_no waiting final final_mem trace info raw (conj Hreach (conj Hcoherent Hrelated))
    Hactual Hretired Htyped Hcompressed eq_refl)
    as (Hwait & fetch_txns & tlb & ic & fetched & t_fetch & Hmatching & Htrace).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final final_mem trace
    Hrelated Hwait Hactual Hretired) as Hnone.
  pose proof (scalar_fencei_fields_source_decode imm rs rd) as Hsource_decode.
  pose proof (scalar_fencei_generated_fields_decode imm rs rd) as Hsail_decode.
  rewrite Hword, Hsource_decode in Hmatching.
  assert (Hbody : forall b state memory, exists run_trace,
      sail_run (sail_scalar_physical_effects b)
        (Sail.execute (scalar_fencei_fields_instruction imm rs rd))
        (state, memory) Sail.RETIRE_SUCCESS (state, memory) run_trace).
  { intros b state memory. eexists.
    change (Sail.execute (scalar_fencei_fields_instruction imm rs rd)) with
      (Sail.execute_FENCEI imm (ST.Regidx rs) (ST.Regidx rd)).
    unfold Sail.execute_FENCEI, ST.Defs.sail_barrier.
    econstructor; [reflexivity|constructor]. }
  pose proof (R_hart_sbuf_nil _ _ (scalar_exact_boundary_hart _ _ _ _ Hrelated)) as Hbuffer.
  destruct (ScalarAccessBoardExactPmaFence.scalar_exact_board_fence_retire_from_fetch
    (scalar_fencei_fields_word imm rs rd) I_FenceI _
    Hsail_decode Hbody sys h s step_no tlb ic ∅ fetch_txns fetched t_fetch
    Hrelated Hwait Hnone Hmatching
    ltac:(intro Hsource; eapply StepUsing_FenceI; eassumption) Htrace)
    as (expected & expected_trace & Hsource & Hrun & _ & Hclock & Hnext & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
    as (Hwaiting & Hend & Hmem & _).
  subst expected.
  split; [exact Hwaiting|].
  exists fetch_txns, tlb.
  split; [exact Hsource|]. split; [reflexivity|].
  split.
  { symmetry. exact (R_hart_pc _ _ (scalar_exact_boundary_hart _ _ _ _ Hnext)). }
  split; [exact Hclock|]. split; [|exact (conj Hmem Hcontrols)].
  split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm)].
  split.
  - destruct Hclock as [[Hschedule _ _] _].
    eapply rt_trans; [exact Hreach|]. now apply scalar_exact_board_silent_steps_reachable.
  - split; [apply icache_byte_matches_ram_empty|exact Hnext].
Qed.

Definition scalar_exact_board_observed_fencei_raw_input i s (mem : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      decode32 (ST.instr_info_instbits info) = Some I_FenceI.

Theorem scalar_exact_board_observed_fencei_raw_ram_outcome_matcher `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors scalar_exact_board_observed_fencei_raw_input.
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
  destruct (scalar_exact_board_reachable_observed_fencei_raw_round initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info (conj Hinvariant Hpmm) Hrun Hretired
    ltac:(now rewrite Hactive) Hcompressed Hword)
    as (_ & txns & tlb & Hsource & _ & _ & Hclock & Hnext & Hmem & Hcontrols).
  eexists _, _, (mkHartMacroObservation HRetired txns).
  split; [exact Hmem|]. constructor.
  - exact Hsource.
  - change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace HRetired). now rewrite Hexit.
  - exact Hclock.
  - exact (proj1 Hnext).
  - exact Hcontrols.
Qed.

Theorem scalar_exact_board_observed_fencei_raw_input_matcher `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_actual_macro_matcher initial_ram disk sectors scalar_exact_board_observed_fencei_raw_input.
Proof.
  exact (scalar_exact_board_actual_macro_matcher_of_ram_outcomes initial_ram disk sectors
    scalar_exact_board_observed_fencei_raw_input
    (scalar_exact_board_observed_fencei_raw_ram_outcome_matcher initial_ram disk sectors)).
Qed.

Theorem scalar_exact_board_observed_fencei_raw_source_matcher `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors scalar_exact_board_observed_fencei_raw_input.
Proof.
  apply scalar_exact_board_source_labelled_matcher_from_ram.
  apply scalar_exact_board_observed_fencei_raw_ram_outcome_matcher.
Qed.
