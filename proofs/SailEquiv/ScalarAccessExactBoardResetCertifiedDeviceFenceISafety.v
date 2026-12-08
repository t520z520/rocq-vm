(** * Cold-reset safety and slot-16 guard with translated devices and FENCE.I *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule MacroScheduleResultTicks SeqMacroOutcome ScheduledOutcomeUniqueness BoardMmioTrace
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaClockedSourceSchedule
  ScalarAccessExactBoardRegisterInput ScalarAccessExactBoardRegisterReplaySynchronized
  ScalarAccessExactBoardRegisterReplayDeviceFenceI
  ScalarAccessExactBoardRelaxedTraceReplay ScalarAccessExactBoardSynchronizedSafety
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Section ColdResetSafety.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).
Context (invariant : SysState -> HartState -> Prop).
Context (safe : HartOutcome -> list BusTxn -> Prop).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Hypothesis relaxed_round_safe : forall sys h obs middle hm,
  invariant sys h ->
  scalar_exact_board_relaxed_trace_round sys h obs middle hm ->
  invariant middle hm /\
  safe (macro_boundary_outcome obs) (board_mmio_trace board (macro_bus_trace obs)).

Theorem scalar_exact_board_certified_device_fencei_schedule_safe_from_reset inputs rounds sf mf :
  let sys := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  invariant sys h ->
  sail_macro_schedule handle (fun i r m =>
    scalar_pmp_slot16_not_tor_locked r ->
    (scalar_exact_board_register_device_fencei_admissible initial_ram disk sectors
      (scalar_exact_board_register_input r (input_step_no i)) r m /\
      (input_exit_wait i = false \/
        ST.register_lookup SailPostlude.sail_hart_state_reg r = ST.HART_ACTIVE tt)) /\
    scalar_pmp_slot16_round_safe 0x80000000 i r m)
    s mem inputs rounds sf mf ->
  Forall2 macro_input_ticks_at_result inputs rounds ->
  Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
  scalar_pmp_slot16_not_tor_locked sf /\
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
  destruct (scalar_exact_board_schedule_from_reset_with_slot16_round_certificates
    0x80000000 _ mem inputs rounds sf mf Hrun) as (Hschedule & Htrace & Hslot).
  split; [exact Htrace|]. split; [exact Hslot|].
  assert (Hsynchronized : exists dst observations,
    scalar_exact_board_synchronized_register_schedule initial_ram disk sectors
      (sys, h) s mem inputs rounds observations dst sf mf).
  { apply scalar_exact_board_synchronized_register_schedule_with_devices_fencei_and_result_tick_from_reset.
    eapply sail_macro_schedule_strengthen_with_result_ticks; eassumption. }
  destruct Hsynchronized as (dst & observations & Hreplay).
  exists dst, observations. split; [exact Hreplay|].
  exact (scalar_exact_board_synchronized_register_schedule_safe initial_ram disk sectors
    invariant safe relaxed_round_safe (sys, h) s mem inputs rounds observations dst sf mf Hreplay Hinitial).
Qed.
End ColdResetSafety.
