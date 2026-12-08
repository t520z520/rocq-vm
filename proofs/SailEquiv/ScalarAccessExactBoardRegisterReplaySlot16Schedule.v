(** * Register-sampled replay of schedules with slot 16 round certificates *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness MacroScheduleTwoWayReplay DirectRelaxedBoard
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardMachinePmmLegalize ScalarAccessBoardExactPmaClockedSourceSchedule
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessExactBoardRegisterInput
  ScalarAccessExactBoardRegisterReplay ScalarAccessExactBoardRelaxedTraceReplay ICacheBoundary
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule.

Open Scope Z_scope.

Section RegisterReplaySlot16Schedule.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).
Local Definition sampled_admission admissible i s (mem : SailPhysicalMemory) :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  admissible (scalar_exact_board_register_input s (input_step_no i)) s mem.

Theorem scalar_exact_board_register_replay_with_slot16_certificates
    admissible s mem inputs rounds sf mf sys h :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors admissible ->
  sail_macro_schedule handle
    (fun i r m => scalar_pmp_slot16_not_tor_locked r ->
      sampled_admission admissible i r m /\ scalar_pmp_slot16_round_safe 0x80000000 i r m)
    s mem inputs rounds sf mf ->
  boundary (sys, h) s mem ->
  scalar_pmp_slot16_not_tor_locked s ->
  exists canonical sysf hf observations,
    let labels := map (fun round => macro_boundary_outcome (fst round)) observations in
    Forall2 scalar_board_run_inputs_agree canonical inputs /\
    scalar_exact_board_relaxed_trace_schedule sys h observations sysf hf /\
    source_outcome_schedule scalar_exact_board_clocked_source_step (sys, h)
      canonical labels (sysf, hf) /\
    sail_schedule_outcomes handle s mem inputs rounds labels /\
    boundary (sysf, hf) sf mf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros Hmatch Hcertificates Hstart Hguard.
  destruct (scalar_exact_board_schedule_with_slot16_round_certificates 0x80000000
    (sampled_admission admissible) s mem inputs rounds sf mf Hcertificates Hguard)
    as (Hschedule & Htrace & Hfinal_guard).
  destruct (scalar_exact_board_schedule_replays_register_inputs initial_ram disk sectors admissible
    s mem inputs rounds sf mf sys h Hmatch Hschedule Hstart)
    as (canonical & sysf & hf & observations & Hinputs & Hrelaxed & Hsource & Hlabels & Hfinal & Hsteps).
  exists canonical, sysf, hf, observations.
  exact (conj Hinputs (conj Hrelaxed (conj Hsource (conj Hlabels (conj Hfinal
    (conj Hsteps (conj Htrace Hfinal_guard))))))).
Qed.

Corollary scalar_exact_board_register_replay_from_reset_with_slot16_certificates
    admissible inputs rounds sf mf :
  let sys := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors admissible ->
  sail_macro_schedule handle
    (fun i r m => scalar_pmp_slot16_not_tor_locked r ->
      sampled_admission admissible i r m /\ scalar_pmp_slot16_round_safe 0x80000000 i r m)
    s mem inputs rounds sf mf ->
  exists canonical sysf hf observations,
    let labels := map (fun round => macro_boundary_outcome (fst round)) observations in
    Forall2 scalar_board_run_inputs_agree canonical inputs /\
    scalar_exact_board_relaxed_trace_schedule sys scalar_board_reset_hart observations sysf hf /\
    source_outcome_schedule scalar_exact_board_clocked_source_step (sys, scalar_board_reset_hart)
      canonical labels (sysf, hf) /\
    sail_schedule_outcomes handle s mem inputs rounds labels /\
    boundary (sysf, hf) sf mf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros sys s mem Hmatch Hcertificates.
  assert (Hinitial : boundary (sys, scalar_board_reset_hart) s mem).
  { split; [|reflexivity]. split.
    - split; [apply rt_refl|].
      split; [apply icache_byte_matches_ram_empty|].
      apply scalar_exact_board_boundary_from_reset. lia.
    - exact (scalar_exact_board_reset_machine_pmm_disabled 0x80000000). }
  exact (scalar_exact_board_register_replay_with_slot16_certificates admissible s mem inputs rounds sf mf
    sys scalar_board_reset_hart Hmatch Hcertificates Hinitial
    (scalar_pmp_slot16_not_tor_locked_exact_board_reset 0x80000000)).
Qed.
End RegisterReplaySlot16Schedule.
