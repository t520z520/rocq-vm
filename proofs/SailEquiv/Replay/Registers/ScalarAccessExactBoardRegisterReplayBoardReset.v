(** * Extended register-sampled board replay from an exact cold boot *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness MacroScheduleTwoWayReplay DirectRelaxedBoard
  ScalarAccessBoardExactPmaClockedSourceSchedule ICacheBoundary ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary ScalarAccessBoardMachinePmmLegalize
  ScalarAccessExactBoardRegisterInput ScalarAccessExactBoardRegisterReplay
  ScalarAccessExactBoardRelaxedTraceReplay ScalarAccessExactBoardRegisterReplayBoard.

Open Scope Z_scope.

Section RegisterReplayBoardReset.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).

Theorem scalar_exact_board_schedule_replays_register_inputs_with_board_cases_from_reset
    inputs rounds sf mf :
  let sys := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  sail_macro_schedule handle
    (scalar_exact_board_register_board_replay_case initial_ram disk sectors)
    s mem inputs rounds sf mf ->
  exists canonical sysf hf observations,
    let labels := map (fun round => macro_boundary_outcome (fst round)) observations in
    Forall2 scalar_board_run_inputs_agree canonical inputs /\
    scalar_exact_board_relaxed_trace_schedule sys h observations sysf hf /\
    source_outcome_schedule scalar_exact_board_clocked_source_step (sys, h)
      canonical labels (sysf, hf) /\
    sail_schedule_outcomes handle s mem inputs rounds labels /\
    boundary (sysf, hf) sf mf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf.
Proof.
  intros sys h s mem Hrun.
  eapply scalar_exact_board_schedule_replays_register_inputs_with_board_cases; [exact Hrun|].
  split; [|reflexivity].
  split.
  - split; [apply rt_refl|].
    split; [apply icache_byte_matches_ram_empty|].
    apply scalar_exact_board_boundary_from_reset. lia.
  - exact (scalar_exact_board_reset_machine_pmm_disabled 0x80000000).
Qed.
End RegisterReplayBoardReset.
