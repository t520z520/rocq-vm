(** * Attaching budgeted WFI timer execution to a certified boot prefix *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  SailBoardInputs MacroSchedule ScheduledOutcomeUniqueness SeqMacroOutcome
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaScheduleComposition ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessExactBoardWfiIdleSuffix ScalarAccessExactBoardWfiWaitingSchedule
  ScalarAccessExactBoardWfiTimerCompare ScalarAccessExactBoardWfiBudget
  ScalarAccessExactBoardWfiWaitingSourceProjection.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_timer_budget_after_certified_prefix `{FloatOps}
    admissible sys0 h0 s0 inputs rounds outcomes observations sys h s step_no fuel :
  let board := sail_rva20s64_board_config 0x80000000 in
  let mem0 := mkSailPhysicalMemory (sys_rom sys0) (sys_ram sys0) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let first_pending := scalar_clint_ticks_until_mtip (sys_clint sys) 0%nat in
  let count := Nat.min fuel (S first_pending) in
  let suffix := repeat HWfiIdle (Nat.min fuel first_pending) ++
    if Nat.ltb first_pending fuel then [HWfiWake] else [] in
  sail_macro_schedule (sail_scalar_physical_effects board) admissible
    s0 mem0 inputs rounds s mem ->
  sail_schedule_outcomes (sail_scalar_physical_effects board) s0 mem0 inputs rounds outcomes ->
  scalar_exact_board_source_labelled_schedule sys0 h0 observations sys h ->
  Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = true ->
  scalar_pmp_slot16_not_tor_locked s ->
  csr_mie (hart_csr h) = Z_to_bv 64 128 ->
  exists suffix_inputs suffix_rounds sysf hf sf,
    sail_schedule_outcomes (sail_scalar_physical_effects board) s0 mem0
      (inputs ++ suffix_inputs) (rounds ++ suffix_rounds) (outcomes ++ suffix) /\
    scalar_exact_board_source_labelled_schedule sys0 h0
      (observations ++ map (fun result => (mkHartMacroObservation result [], [])) suffix) sysf hf /\
    map input_step_no (inputs ++ suffix_inputs) =
      map input_step_no inputs ++ scalar_wfi_idle_step_numbers count step_no /\
    map input_mtime (inputs ++ suffix_inputs) =
      map input_mtime inputs ++ scalar_wfi_sampled_times count (sys_clint sys) /\
    R_scalar_exact_board_boundary 0x80000000 sysf hf sf /\
    hart_wait hf = Nat.leb fuel first_pending /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) (rounds ++ suffix_rounds) /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros board mem0 mem first_pending count suffix Hschedule Houtcomes Hobservations Hsafe Hboundary
    Hwaiting Hslot Hmie.
  destruct (scalar_exact_board_wfi_timer_replay_with_budget 0x80000000 fuel sys h s step_no
    Hboundary Hwaiting Hslot Hmie)
    as (suffix_inputs & suffix_rounds & sysf & hf & sf & Hsuffix & Hsource & Hnumber & Htime
      & _ & Hfinal & Hwake & Hsafe_suffix & Hslot_final).
  pose proof (scalar_exact_board_wfi_waiting_schedule_projects_labels _ _ _ _ _ _ Hsource)
    as Hlabels.
  exists suffix_inputs, suffix_rounds, sysf, hf, sf.
  split; [eapply sail_macro_schedule_app_outcomes; eassumption|].
  split; [eapply scalar_exact_board_source_labelled_schedule_app; eassumption|].
  split; [rewrite map_app; now rewrite Hnumber|].
  split; [rewrite map_app; now rewrite Htime|].
  split; [exact Hfinal|]. split; [exact Hwake|].
  split; [apply Forall_app; now split|exact Hslot_final].
Qed.
