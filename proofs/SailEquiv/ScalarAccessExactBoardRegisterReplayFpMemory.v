(** * Cold-reset register replay for mixed translated and FP memory rounds *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule MacroScheduleResultTicks SeqMacroOutcome ScheduledOutcomeUniqueness BoardMmioTrace DirectRelaxedBoard ICacheBoundary ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary ScalarAccessBoardMachinePmmLegalize
  ScalarAccessExactBoardRegisterReplaySynchronized ScalarAccessExactBoardRegisterReplayResultTick
  ScalarAccessExactBoardRegisterInput ScalarAccessExactBoardSynchronizedSafety
  ScalarAccessExactBoardRelaxedTraceReplay ScalarAccessBoardExactPmaClockedSourceSchedule
  ScalarAccessExactBoardMixedObservedReplay
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay.

From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.

Section FpMemory.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_synchronized_register_schedule_with_fp_memory_and_result_tick_from_reset
    inputs rounds sf mf :
  let sys := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  sail_macro_schedule handle (scalar_exact_board_register_active_exit_result_tick_case
    (scalar_exact_board_mixed_observed_with_fp_memory_input initial_ram disk sectors)) s mem inputs rounds sf mf ->
  exists dst observations,
    scalar_exact_board_synchronized_register_schedule initial_ram disk sectors
      (sys, h) s mem inputs rounds observations dst sf mf.
Proof.
  intros sys h s mem Hrun.
  eapply scalar_exact_board_match_active_exit_register_schedule_with_result_tick.
  - apply scalar_exact_board_mixed_observed_with_fp_memory_source_matcher.
  - exact Hrun.
  - split; [|reflexivity].
    split.
    + split; [apply rt_refl|].
      split; [apply icache_byte_matches_ram_empty|].
      apply scalar_exact_board_boundary_from_reset. lia.
    + exact (scalar_exact_board_reset_machine_pmm_disabled 0x80000000).
Qed.
Theorem scalar_exact_board_synchronized_register_schedule_with_fp_memory_and_actual_ticks_from_reset
    inputs rounds sf mf :
  let sys := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  sail_macro_schedule handle (fun i r m =>
    scalar_exact_board_mixed_observed_with_fp_memory_input initial_ram disk sectors
      (scalar_exact_board_register_input r (input_step_no i)) r m /\
    (input_exit_wait i = false \/
      ST.register_lookup SailPostlude.sail_hart_state_reg r = ST.HART_ACTIVE tt))
    s mem inputs rounds sf mf ->
  Forall2 macro_input_ticks_at_result inputs rounds ->
  exists dst observations,
    scalar_exact_board_synchronized_register_schedule initial_ram disk sectors
      (sys, h) s mem inputs rounds observations dst sf mf.
Proof.
  intros sys h s mem Hrun Hticks.
  apply scalar_exact_board_synchronized_register_schedule_with_fp_memory_and_result_tick_from_reset.
  eapply sail_macro_schedule_strengthen_with_result_ticks; eassumption.
Qed.

Context (invariant : SysState -> HartState -> Prop).
Context (safe : HartOutcome -> list BusTxn -> Prop).

Hypothesis relaxed_round_safe : forall sys h obs middle hm,
  invariant sys h ->
  scalar_exact_board_relaxed_trace_round sys h obs middle hm ->
  invariant middle hm /\
  safe (macro_boundary_outcome obs) (board_mmio_trace board (macro_bus_trace obs)).

Theorem scalar_exact_board_fp_memory_actual_tick_schedule_safe_from_reset inputs rounds sf mf :
  let sys := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  invariant sys h ->
  sail_macro_schedule handle (fun i r m =>
    scalar_exact_board_mixed_observed_with_fp_memory_input initial_ram disk sectors
      (scalar_exact_board_register_input r (input_step_no i)) r m /\
    (input_exit_wait i = false \/
      ST.register_lookup SailPostlude.sail_hart_state_reg r = ST.HART_ACTIVE tt))
    s mem inputs rounds sf mf ->
  Forall2 macro_input_ticks_at_result inputs rounds ->
  exists dst observations,
    let labels := map (fun round => macro_boundary_outcome (fst round)) observations in
    scalar_exact_board_synchronized_register_schedule initial_ram disk sectors
      (sys, h) s mem inputs rounds observations dst sf mf /\
    sail_schedule_outcomes handle s mem inputs rounds labels /\
    Forall2 safe labels (map snd observations) /\
    scalar_exact_board_clocked_replay_boundary initial_ram disk sectors dst sf mf /\
    invariant (fst dst) (snd dst).
Proof.
  intros sys h s mem Hinitial Hrun Hticks.
  destruct (scalar_exact_board_synchronized_register_schedule_with_fp_memory_and_actual_ticks_from_reset
    inputs rounds sf mf Hrun Hticks) as (dst & observations & Hschedule).
  exists dst, observations. split; [exact Hschedule|].
  exact (scalar_exact_board_synchronized_register_schedule_safe initial_ram disk sectors
    invariant safe relaxed_round_safe (sys, h) s mem inputs rounds observations dst sf mf Hschedule Hinitial).
Qed.
End FpMemory.
