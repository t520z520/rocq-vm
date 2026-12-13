(** * Replay the checked board cases using relaxed steps and the same clock inputs *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness MacroScheduleTwoWayReplay DirectRelaxedBoard
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardExactPmaClockedSourceSchedule
  ICacheBoundary ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardMachinePmmLegalize
  ScalarAccessExactBoardRamSourceMatcher ScalarAccessBoardExactPmaObservedFenceIorw
  ScalarAccessExactBoardSourceReplayCases ScalarAccessBoardExactPmaTranslatedMemoryLoadReplay
  ScalarAccessExactBoardRelaxedTraceReplay ScalarAccessExactBoardClockedRelaxedReplay.

Open Scope Z_scope.

Section ClockedCoveredReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).

Definition scalar_exact_board_covered_clocked_case i s mem :=
  (exists case, scalar_exact_board_replay_case_input initial_ram disk sectors case i s mem) \/
  scalar_exact_board_translated_memory_load_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_fence_iorw_input i s mem.

Lemma scalar_exact_board_covered_clocked_matcher :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    scalar_exact_board_covered_clocked_case.
Proof.
  apply scalar_exact_board_source_labelled_matcher_union.
  - apply scalar_exact_board_source_matcher_for_replay_cases.
  - apply scalar_exact_board_source_labelled_matcher_union.
    + apply scalar_exact_board_translated_memory_load_source_matcher.
    + apply scalar_exact_board_source_labelled_matcher_from_ram.
      apply scalar_exact_board_observed_fence_iorw_ram_outcome_matcher.
Qed.

Theorem scalar_exact_board_covered_sail_schedule_in_relaxed_trace
    s mem inputs rounds sf mf sys h :
  sail_macro_schedule handle
    (scalar_exact_board_clocked_replay_input initial_ram disk sectors
      scalar_exact_board_covered_clocked_case)
    s mem inputs rounds sf mf ->
  boundary (sys, h) s mem ->
  exists sysf hf observations,
    let labels := map (fun round => macro_boundary_outcome (fst round)) observations in
    scalar_exact_board_relaxed_trace_schedule sys h observations sysf hf /\
    source_outcome_schedule scalar_exact_board_clocked_source_step (sys, h)
      inputs labels (sysf, hf) /\
    sail_schedule_outcomes handle s mem inputs rounds labels /\
    boundary (sysf, hf) sf mf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf.
Proof.
  exact (scalar_exact_board_sail_schedule_in_relaxed_trace initial_ram disk sectors
    scalar_exact_board_covered_clocked_case s mem inputs rounds sf mf sys h
    scalar_exact_board_covered_clocked_matcher).
Qed.
Theorem scalar_exact_board_covered_sail_schedule_in_relaxed_trace_from_reset
    inputs rounds sf mf :
  let sys := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  sail_macro_schedule handle
    (scalar_exact_board_clocked_replay_input initial_ram disk sectors
      scalar_exact_board_covered_clocked_case)
    s mem inputs rounds sf mf ->
  exists sysf hf observations,
    let labels := map (fun round => macro_boundary_outcome (fst round)) observations in
    scalar_exact_board_relaxed_trace_schedule sys h observations sysf hf /\
    source_outcome_schedule scalar_exact_board_clocked_source_step (sys, h)
      inputs labels (sysf, hf) /\
    sail_schedule_outcomes handle s mem inputs rounds labels /\
    boundary (sysf, hf) sf mf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf.
Proof.
  intros sys h s mem Hrun.
  eapply scalar_exact_board_covered_sail_schedule_in_relaxed_trace; [exact Hrun|].
  split; [|reflexivity].
  split.
  - split; [apply rt_refl|].
    split; [apply icache_byte_matches_ram_empty|].
    apply scalar_exact_board_boundary_from_reset. lia.
  - exact (scalar_exact_board_reset_machine_pmm_disabled 0x80000000).
Qed.
End ClockedCoveredReplay.
