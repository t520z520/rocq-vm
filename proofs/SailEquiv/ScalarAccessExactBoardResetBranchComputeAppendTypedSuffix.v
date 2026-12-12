(** Append an arbitrary typed outcome suffix after a generated cold-reset
    mixed compute prefix.  The suffix endpoint and schedule may depend on the
    concrete prefix witness. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge RamWriteAdapter SailMacro SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule BoardMmioTrace SeqMacroOutcome
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchFaultSchedule ICacheBoundary
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaRamOutcomeScheduleAppend
  ScalarAccessBoardExactPmaRamOutcomeSailSchedule
  ScalarAccessBoardExactPmaRamOutcomeSailRelaxed
  ScalarAccessBoardExactPmaRamOutcomeRelaxedTrace
  ScalarAccessExactBoardResetIntegerBranchComputePureLean
  ScalarAccessExactBoardResetBranchComputeRoundInterface
  ScalarAccessExactBoardResetBranchComputeClosed.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma.
Import ListNotations.
Open Scope Z_scope.

Local Notation reset_board := (sail_rva20s64_board_config 0x80000000).
Local Notation reset_sys := (scalar_board_reset_sys 0x80000000).
Local Notation reset_sail_state :=
  (scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000)).
Local Definition reset_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section TypedSingleton.
Context `{FO : FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Lemma scalar_exact_board_ram_outcome_singleton
    (sys : SysState) (h : HartState) (s : ST.regstate)
    (i : macro_input) (waiting : bool) (sys1 : SysState) (h1 : HartState)
    (s1 : ST.regstate) (trace : list SailEvent) (observation : HartMacroObservation) :
  sail_macro_step (sail_scalar_physical_effects reset_board)
    (input_step_no i) (input_exit_wait i) (input_tick i)
    s (reset_memory sys) waiting s1 (reset_memory sys1) trace ->
  scalar_exact_board_ram_outcome_round initial_ram disk sectors
    i sys h s waiting sys1 h1 s1 trace observation ->
  scalar_exact_board_ram_outcome_schedule initial_ram disk sectors
    sys h s [i] [(waiting, s1, reset_memory sys1, trace)] [observation] sys1 h1.
Proof.
  intros Hrun Hround.
  eapply ScalarRamOutcomeScheduleNext; [exact Hrun|exact Hround|constructor].
Qed.
End TypedSingleton.

Theorem scalar_exact_board_reset_branch_compute_append_typed_suffix
    `{FO : FloatOps} (ram : RamState) (disk : gmap Z byte) (sectors : Z)
    (steps : list reset_branch_compute_step) :
  (forall sys h s n x,
    reset_branch_compute_family_round_at ram disk sectors sys h s n x) ->
  reset_branch_compute_encoding_certificate ram scalar_board_reset_hart steps ->
  (forall inputs boundaries observations sysmid hmid smid,
    scalar_exact_board_ram_outcome_schedule ram disk sectors
      (reset_sys ram disk sectors) scalar_board_reset_hart reset_sail_state
      inputs boundaries observations sysmid hmid ->
    length observations = length steps ->
    scalar_ram_outcome_last_state reset_sail_state boundaries = smid ->
    scalar_exact_board_fetch_fault_invariant ram disk sectors sysmid hmid smid ->
    reset_memory sysmid = reset_memory (reset_sys ram disk sectors) ->
    hmid = fold_left (reset_branch_compute_next_hart ram) steps scalar_board_reset_hart ->
    exists tail_inputs tail_boundaries tail_observations sysf hf,
      scalar_exact_board_ram_outcome_schedule ram disk sectors
        sysmid hmid smid tail_inputs tail_boundaries tail_observations sysf hf) ->
  exists inputs boundaries observations sysf hf,
    scalar_exact_board_ram_outcome_schedule ram disk sectors
      (reset_sys ram disk sectors) scalar_board_reset_hart reset_sail_state
      inputs boundaries observations sysf hf /\
    sail_macro_schedule (sail_scalar_physical_effects reset_board)
      (fun _ _ _ => True) reset_sail_state (reset_memory (reset_sys ram disk sectors))
      inputs boundaries (scalar_ram_outcome_last_state reset_sail_state boundaries)
      (reset_memory sysf) /\
    (forall admissible sail_boundaries sailf memf,
      sail_macro_schedule (sail_scalar_physical_effects reset_board)
        admissible reset_sail_state (reset_memory (reset_sys ram disk sectors))
        inputs sail_boundaries sailf memf ->
      sail_boundaries = boundaries /\
      sailf = scalar_ram_outcome_last_state reset_sail_state boundaries /\
      memf = reset_memory sysf /\
      scalar_exact_board_ram_relaxed_trace_schedule
        (reset_sys ram disk sectors) scalar_board_reset_hart
        (map (fun observation =>
          (observation, board_mmio_trace reset_board
            (macro_bus_trace observation))) observations)
        sysf hf).
Proof.
  intros Hround Hcert Hsuffix.
  destruct (scalar_exact_board_reset_branch_compute_closed
      ram disk sectors steps Hround Hcert)
    as (prefix_inputs & prefix_boundaries & prefix_observations
      & prefix_sys & prefix_hart & prefix_state
      & Hprefix & Hlength & Hlast & Hinv & Hmem & Hfinalhart).
  destruct (Hsuffix prefix_inputs prefix_boundaries prefix_observations
      prefix_sys prefix_hart prefix_state Hprefix Hlength Hlast Hinv Hmem Hfinalhart)
    as (tail_inputs & tail_boundaries & tail_observations
      & sysf & hf & Htail).
  assert (Htail' : scalar_exact_board_ram_outcome_schedule ram disk sectors
      prefix_sys prefix_hart
      (scalar_ram_outcome_last_state reset_sail_state prefix_boundaries)
      tail_inputs tail_boundaries tail_observations sysf hf).
  { rewrite Hlast. exact Htail. }
  set (inputs := prefix_inputs ++ tail_inputs).
  set (boundaries := prefix_boundaries ++ tail_boundaries).
  set (observations := prefix_observations ++ tail_observations).
  exists inputs, boundaries, observations, sysf, hf.
  assert (Hcombined : scalar_exact_board_ram_outcome_schedule ram disk sectors
      (reset_sys ram disk sectors) scalar_board_reset_hart reset_sail_state
      inputs boundaries observations sysf hf).
  { unfold inputs, boundaries, observations.
    eapply scalar_exact_board_ram_outcome_schedule_append; eassumption. }
  split; [exact Hcombined|].
  split.
  - exact (scalar_exact_board_ram_outcome_schedule_has_sail_schedule
      ram disk sectors (reset_sys ram disk sectors) scalar_board_reset_hart
      reset_sail_state inputs boundaries observations sysf hf Hcombined).
  - intros admissible sail_boundaries sailf memf Hsail.
    exact (scalar_exact_board_certified_sail_schedule_has_relaxed_trace
      ram disk sectors (reset_sys ram disk sectors) scalar_board_reset_hart
      reset_sail_state inputs boundaries observations sysf hf
      admissible sail_boundaries sailf memf Hcombined Hsail).
Qed.
