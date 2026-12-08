(** * Preserve the exact data and device witnesses under register sampling *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness DirectRelaxedBoard
  ScalarAccessBoardExactPmaClockedSourceSchedule
  ScalarAccessBoardExactPmaDataOutcomeSchedule ScalarAccessBoardExactPmaLabelledMemoryCsrReplay
  ScalarAccessExactBoardRegisterInput.

Open Scope Z_scope.

Section RegisterDataReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).
Local Notation clocked := (scalar_exact_board_clocked_replay_input initial_ram disk sectors).

Local Lemma scalar_exact_board_clocked_schedule_has_covered_cases covered
    s mem inputs rounds sf mf :
  sail_macro_schedule handle (clocked covered) s mem inputs rounds sf mf ->
  sail_macro_schedule handle covered s mem inputs rounds sf mf.
Proof.
  induction 1 as [s mem |
    s mem i waiting si mi trace inputs rounds sf mf [Hcase _] Hrun Hrest IH].
  - constructor.
  - econstructor; eassumption.
Qed.

Theorem scalar_exact_board_register_schedule_replays_data_outcomes covered
    s mem inputs rounds sf mf sys h :
  scalar_exact_board_data_outcome_matcher initial_ram disk sectors covered ->
  sail_macro_schedule handle
    (fun i r m => input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
      covered (scalar_exact_board_register_input r (input_step_no i)) r m)
    s mem inputs rounds sf mf ->
  boundary (sys, h) s mem ->
  let canonical := scalar_exact_board_sample_schedule s inputs rounds in
  exists sysf hf observations,
    Forall2 scalar_board_run_inputs_agree canonical inputs /\
    scalar_exact_board_data_outcome_schedule initial_ram disk sectors
      sys h s canonical rounds observations sysf hf /\
    sail_schedule_outcomes handle s mem inputs rounds
      (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    boundary (sysf, hf) sf mf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf.
Proof.
  intros Hmatch Hrun [Hstart Hmemory].
  destruct (scalar_exact_board_sample_schedule_correct initial_ram disk sectors covered
    s mem inputs rounds sf mf Hrun) as (Hinputs & Hclocked).
  set (canonical := scalar_exact_board_sample_schedule s inputs rounds) in *.
  pose proof (scalar_exact_board_clocked_schedule_has_covered_cases
    covered s mem canonical rounds sf mf Hclocked) as Hcovered.
  destruct (scalar_exact_board_replay_data_outcome_schedule_with_matcher initial_ram disk sectors
    covered s mem canonical rounds sf mf Hmatch Hcovered sys h Hmemory Hstart)
    as (sysf & hf & observations & Hdata & Hfinal & Hfinal_memory).
  pose proof (scalar_exact_board_data_outcome_schedule_projects_outcomes initial_ram disk sectors
    sys h s canonical rounds observations sysf hf Hdata) as Hlabels.
  change (mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) in Hmemory.
  assert (Hactual : sail_schedule_outcomes handle s mem inputs rounds
    (map (fun round => macro_boundary_outcome (fst round)) observations)).
  { rewrite Hmemory. eapply sail_schedule_outcomes_with_agreeing_run_inputs; eassumption. }
  exists sysf, hf, observations.
  split; [exact Hinputs|]. split; [exact Hdata|]. split; [exact Hactual|].
  split; [exact (conj Hfinal Hfinal_memory)|].
  eapply scalar_exact_board_data_outcome_schedule_is_relaxed. exact Hdata.
Qed.

Corollary scalar_exact_board_register_schedule_replays_memory_csr_outcomes
    s mem inputs rounds sf mf sys h :
  sail_macro_schedule handle
    (fun i r m => input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
      scalar_exact_board_labelled_memory_csr_input initial_ram disk sectors
        (scalar_exact_board_register_input r (input_step_no i)) r m)
    s mem inputs rounds sf mf ->
  boundary (sys, h) s mem ->
  let canonical := scalar_exact_board_sample_schedule s inputs rounds in
  exists sysf hf observations,
    Forall2 scalar_board_run_inputs_agree canonical inputs /\
    scalar_exact_board_data_outcome_schedule initial_ram disk sectors
      sys h s canonical rounds observations sysf hf /\
    sail_schedule_outcomes handle s mem inputs rounds
      (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    boundary (sysf, hf) sf mf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf.
Proof.
  apply scalar_exact_board_register_schedule_replays_data_outcomes.
  apply scalar_exact_board_labelled_memory_csr_matcher.
Qed.
End RegisterDataReplay.
