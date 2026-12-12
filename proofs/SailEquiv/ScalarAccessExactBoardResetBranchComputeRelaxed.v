(** Cold-reset compute/branch replay plus generated-schedule relaxed-trace
    inclusion, for any per-step actual round provider. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  MacroSchedule SailPhysicalBus SailScalarPhysicalBus BoardMmioTrace SeqMacroOutcome
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPmaBoundary ICacheBoundary
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaRamOutcomeScheduleAppend
  ScalarAccessBoardExactPmaRamOutcomeSailSchedule
  ScalarAccessBoardExactPmaRamOutcomeSailRelaxed
  ScalarAccessBoardExactPmaRamOutcomeRelaxedTrace
  Sv39EquivPmpScan ScalarAccessExactBoardResetIntegerBranchComputePureLean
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

Theorem scalar_exact_board_reset_branch_compute_sail_relaxed
    `{FO : FloatOps} ram disk sectors steps
    (Hround : forall sys h s n x,
      reset_branch_compute_family_round_at ram disk sectors sys h s n x) :
  reset_branch_compute_encoding_certificate ram
    scalar_board_reset_hart steps ->
  exists inputs boundaries observations sysf hf sf,
    scalar_exact_board_ram_outcome_schedule ram disk sectors
      (reset_sys ram disk sectors) scalar_board_reset_hart reset_sail_state
      inputs boundaries observations sysf hf /\
    length observations = length steps /\
    scalar_ram_outcome_last_state reset_sail_state boundaries = sf /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sysf hf sf /\
    reset_memory sysf = reset_memory (reset_sys ram disk sectors) /\
    sail_macro_schedule (sail_scalar_physical_effects reset_board)
      (fun _ _ _ => True) reset_sail_state
      (reset_memory (reset_sys ram disk sectors))
      inputs boundaries sf (reset_memory sysf) /\
    (forall admissible sail_boundaries sailf memf,
      sail_macro_schedule (sail_scalar_physical_effects reset_board)
        admissible reset_sail_state (reset_memory (reset_sys ram disk sectors))
        inputs sail_boundaries sailf memf ->
      sail_boundaries = boundaries /\
      sailf = sf /\
      memf = reset_memory sysf /\
      scalar_exact_board_ram_relaxed_trace_schedule
        (reset_sys ram disk sectors) scalar_board_reset_hart
        (map (fun observation =>
          (observation, board_mmio_trace reset_board
            (macro_bus_trace observation))) observations)
        sysf hf).
Proof.
  intro Hcert.
  destruct (scalar_exact_board_reset_branch_compute_closed
      ram disk sectors steps Hround Hcert)
    as (inputs & boundaries & observations & sysf & hf & sf
      & Htyped & Hlength & Hlast & Hinvf & Hmemory & _).
  exists inputs, boundaries, observations, sysf, hf, sf.
  split; [exact Htyped|].
  split; [exact Hlength|].
  split; [exact Hlast|].
  split; [exact Hinvf|].
  split; [exact Hmemory|].
  split.
  - rewrite <- Hlast.
    exact (scalar_exact_board_ram_outcome_schedule_has_sail_schedule
      ram disk sectors (reset_sys ram disk sectors) scalar_board_reset_hart
      reset_sail_state inputs boundaries observations sysf hf Htyped).
  - intros admissible sail_boundaries sailf memf Hsail.
    destruct (scalar_exact_board_certified_sail_schedule_has_relaxed_trace
      ram disk sectors (reset_sys ram disk sectors) scalar_board_reset_hart
      reset_sail_state inputs boundaries observations sysf hf
      admissible sail_boundaries sailf memf Htyped Hsail)
      as (Hbounds & Hstate & Hmem & Hrelaxed).
    exact (conj Hbounds (conj (eq_trans Hstate Hlast) (conj Hmem Hrelaxed))).
Qed.
