(** Cold-reset mixed RVC/upper/BaseALU/branch schedule with concrete round
    adapters and the generated-schedule relaxed-trace corollary. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetIntegerBranchComputePureLean.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetBranchComputeRoundInterface.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetBranchComputeRoundDispatcher.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetBranchComputeRelaxed.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetRvcConcreteRoundAdapter.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetUpperConcreteRoundAdapter.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetBranchComputeBaseAluAdapter.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetBranchComputeBranchAdapter.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeRelaxedTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeScheduleAppend.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reset_branch_compute_concrete_sail_relaxed
    `{FO : FloatOps} (ram : RamState) (disk : gmap Z byte) (sectors : Z)
    (steps : list reset_branch_compute_step) :
  reset_branch_compute_encoding_certificate ram scalar_board_reset_hart steps ->
  exists inputs boundaries observations sysf hf sf,
    scalar_exact_board_ram_outcome_schedule ram disk sectors
      (scalar_board_reset_sys 0x80000000 ram disk sectors)
      scalar_board_reset_hart
      (scalar_configure_exact_board_pma 0x80000000
        (scalar_board_reset_sail_state 0x80000000))
      inputs boundaries observations sysf hf /\
    length observations = length steps /\
    scalar_ram_outcome_last_state
      (scalar_configure_exact_board_pma 0x80000000
        (scalar_board_reset_sail_state 0x80000000)) boundaries = sf /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sysf hf sf /\
    reset_adapter_memory sysf =
      reset_adapter_memory (scalar_board_reset_sys 0x80000000 ram disk sectors) /\
    sail_macro_schedule (sail_scalar_physical_effects
        (sail_rva20s64_board_config 0x80000000))
      (fun _ _ _ => True)
      (scalar_configure_exact_board_pma 0x80000000
        (scalar_board_reset_sail_state 0x80000000))
      (reset_adapter_memory (scalar_board_reset_sys 0x80000000 ram disk sectors))
      inputs boundaries sf (reset_adapter_memory sysf) /\
    (forall admissible sail_boundaries sailf memf,
      sail_macro_schedule (sail_scalar_physical_effects
          (sail_rva20s64_board_config 0x80000000))
        admissible
        (scalar_configure_exact_board_pma 0x80000000
          (scalar_board_reset_sail_state 0x80000000))
        (reset_adapter_memory (scalar_board_reset_sys 0x80000000 ram disk sectors))
        inputs sail_boundaries sailf memf ->
      sail_boundaries = boundaries /\ sailf = sf /\
      memf = reset_adapter_memory sysf /\
      scalar_exact_board_ram_relaxed_trace_schedule
        (scalar_board_reset_sys 0x80000000 ram disk sectors)
        scalar_board_reset_hart
        (map (fun observation =>
          (observation, board_mmio_trace
            (sail_rva20s64_board_config 0x80000000)
            (macro_bus_trace observation))) observations)
        sysf hf).
Proof.
  intro Hcert.
  assert (Hround : forall sys h s n x,
      reset_branch_compute_family_round_at ram disk sectors sys h s n x).
  {
    eapply scalar_exact_board_reset_branch_compute_round_dispatcher.
    - exact (scalar_exact_board_reset_rvc_concrete_round_at ram disk sectors).
    - exact (scalar_exact_board_reset_upper_concrete_round_at ram disk sectors).
    - exact (scalar_exact_board_reset_basealu_forward_round_at ram disk sectors).
    - exact (scalar_exact_board_reset_branch_compute_branch_round_at ram disk sectors).
  }
  exact (scalar_exact_board_reset_branch_compute_sail_relaxed
    ram disk sectors steps Hround Hcert).
Qed.
