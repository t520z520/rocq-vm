(** Lift a mixed encoding certificate to a typed sequence of actual rounds. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart CSR FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardControlFlowRamSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetIntegerBranchComputePureLean.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetBranchComputeRoundInterface.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeScheduleAppend.

Section ResetComputeSchedule.
Context `{FO : FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Theorem scalar_exact_board_reset_branch_compute_encoding_schedule
    (Hround : forall sys h s n x,
      reset_branch_compute_family_round_at initial_ram disk sectors sys h s n x)
    (sys : SysState) (h : HartState) (s : ST.regstate)
    (n : Z) (steps : list reset_branch_compute_step) :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  reset_branch_compute_ready h ->
  csr_pmp (hart_csr h) = csr_pmp (hart_csr scalar_board_reset_hart) ->
  reset_branch_compute_encoding_certificate (sys_ram sys) h steps ->
  exists inputs boundaries observations sysf hf sf,
    scalar_exact_board_ram_outcome_schedule initial_ram disk sectors
      sys h s inputs boundaries observations sysf hf /\
    length observations = length steps /\
    scalar_ram_outcome_last_state s boundaries = sf /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sysf hf sf /\
    reset_adapter_memory sysf = reset_adapter_memory sys /\
    hf = fold_left (reset_branch_compute_next_hart (sys_ram sys)) steps h.
Proof.
  intros Hinv Hready Hpmp Hcert.
  pose proof (reset_branch_compute_encoding_to_control_flow_certificate
    (sys_ram sys) (csr_pmp (hart_csr h)) h steps Hpmp Hcert) as Hpath.
  exact (@ScalarAccessExactBoardControlFlowRamSchedule.control_flow_ram_schedule_with_final_hart
    FO initial_ram disk sectors reset_branch_compute_step
    reset_branch_compute_next_pc reset_branch_compute_next_hart
    reset_branch_compute_ready reset_branch_compute_head reset_adapter_input
    Hround sys h s n steps Hinv Hready Hpath).
Qed.

End ResetComputeSchedule.
