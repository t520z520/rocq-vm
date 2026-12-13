(** * Replay labelled RAM outcomes with the served fetch recovered from observation *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule ScalarAccessPointerMask ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaRawRamOutcomeSchedule ScalarAccessBoardExactPmaComputedRamOutcomeReplay
  ScalarAccessBoardExactPmaRawRamRetirementFromObservation
  ScalarAccessBoardExactPmaObservedRawDataTrapAdmissions DirectRelaxedBoard.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ObservedRawRamOutcomeReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_observed_raw_ram_outcome_admissible i s mem : Prop :=
  scalar_exact_board_computed_ram_outcome_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_raw_compatible_ram_retirement_from_observation_input
    initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_raw_data_trap_input initial_ram disk sectors i s mem.

Theorem scalar_exact_board_observed_raw_ram_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_raw_ram_outcome_admissible.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm [Hprior | [Hretired | Htrap]] Hrun.
  - exact (scalar_exact_board_computed_ram_outcome_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hprior Hrun).
  - apply (scalar_exact_board_raw_ram_outcome_schedule_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm); [|exact Hrun].
    left. now apply scalar_exact_board_observed_retirement_implies_raw_compatible_ram_input.
  - apply (scalar_exact_board_raw_ram_outcome_schedule_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm); [|exact Hrun].
    right. now apply scalar_exact_board_observed_raw_data_trap_is_framed.
Qed.

Theorem scalar_exact_board_replay_observed_raw_ram_outcomes_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_observed_raw_ram_outcome_admissible
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_ram_outcome_schedule initial_ram disk sectors sys0 h0 s0
      inputs boundaries observations sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ scalar_pmm_disabled sf PrivM /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  destruct (scalar_exact_board_replay_ram_outcome_schedule_from_reset initial_ram disk sectors
    scalar_exact_board_observed_raw_ram_outcome_admissible inputs boundaries sf memf
    scalar_exact_board_observed_raw_ram_outcome_matcher Hschedule)
    as (sysf & hf & observations & Hreplay & Hfinal).
  exists sysf, hf, observations. split; [exact Hreplay|]. split; [|exact Hfinal].
  exact (scalar_exact_board_ram_outcome_schedule_is_relaxed initial_ram disk sectors
    sys0 h0 s0 inputs boundaries observations sysf hf Hreplay).
Qed.

End ObservedRawRamOutcomeReplay.
