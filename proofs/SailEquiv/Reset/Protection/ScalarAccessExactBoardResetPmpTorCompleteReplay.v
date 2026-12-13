(** * One exact reset TOR execution with source labels, empty MMIO and slot 16 safety *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SailScheduleDeterminism SeqMacroOutcome ScheduledOutcomeUniqueness SailPhysicalBus
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessExactBoardPmpTorReplayPhases
  ScalarAccessExactBoardResetPmpTorImage ScalarAccessExactBoardResetPmpTorSchedule
  ScalarAccessExactBoardResetPmpTorTypedSchedule ScalarAccessExactBoardResetPmpTorTypedSafeSchedule
  ScalarAccessExactBoardPmpTorFetchOnlyPhases ScalarAccessBoardExactPmaFetchOnlyReplay
  ScalarAccessExactBoardResetPmpTorFetchOnlySchedule.

Open Scope Z_scope.

Section TorCompleteReplay.
Context `{FloatOps}.
Context (disk : gmap Z byte) (sectors : Z).

Local Notation handle := ScalarAccessBoardExactPmaFetchOnlyReplay.handle.
Local Notation board_memory := ScalarAccessBoardExactPmaFetchOnlyReplay.board_memory.

Definition scalar_exact_board_tor_complete_execution image rounds boundaries trapped : Prop :=
  let sys := scalar_board_reset_sys 0x80000000 image disk sectors in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  exists sysf hf observations,
    sail_macro_schedule handle (scalar_exact_board_tor_replay_input image disk sectors)
      s (board_memory sys) rounds boundaries trapped (board_memory sys) /\
    sail_schedule_outcomes handle s (board_memory sys) rounds boundaries
      (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    scalar_exact_board_source_labelled_schedule sys scalar_board_reset_hart observations sysf hf /\
    map (fun round => macro_boundary_outcome (fst round)) observations = scalar_reset_pmp_tor_expected_outcomes /\
    Forall (fun round => snd round = nil) observations /\
    Forall (fun boundary => Forall scalar_pmp_slot16_event_safe (snd boundary)) boundaries /\
    scalar_pmp_slot16_not_tor_locked trapped /\
    sys_ram sysf = image.

Local Lemma scalar_tor_complete_from_schedules image rounds boundaries trapped fetch_boundaries fetch_trapped :
  let sys := scalar_board_reset_sys 0x80000000 image disk sectors in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_tor_fetch_only_input
    s (board_memory sys) rounds fetch_boundaries fetch_trapped (board_memory sys) ->
  sail_macro_schedule handle (scalar_exact_board_tor_replay_input image disk sectors)
    s (board_memory sys) rounds boundaries trapped (board_memory sys) ->
  sail_schedule_outcomes handle s (board_memory sys) rounds boundaries scalar_reset_pmp_tor_expected_outcomes ->
  Forall (fun boundary => Forall scalar_pmp_slot16_event_safe (snd boundary)) boundaries ->
  scalar_pmp_slot16_not_tor_locked trapped ->
  scalar_exact_board_tor_complete_execution image rounds boundaries trapped.
Proof.
  intros sys s Hfetch Hrun Hlabels Hsafe Hfinal.
  destruct (sail_macro_schedule_deterministic handle
    scalar_exact_board_tor_fetch_only_input (scalar_exact_board_tor_replay_input image disk sectors)
    s (board_memory sys) rounds fetch_boundaries fetch_trapped (board_memory sys) boundaries trapped (board_memory sys) Hfetch Hrun)
    as (Hboundaries & Htrapped & _).
  subst fetch_boundaries fetch_trapped.
  destruct (scalar_exact_board_replay_fetch_only_schedule_from_reset image disk sectors
    scalar_exact_board_tor_fetch_only_input rounds boundaries trapped (board_memory sys)
    (scalar_exact_board_tor_fetch_only_matcher image disk sectors) Hfetch)
    as (sysf & hf & observations & Hsource & Hobs & Hempty & Hmemory).
  pose proof (sail_schedule_outcomes_unique handle s (board_memory sys) rounds boundaries
    _ _ Hobs Hlabels) as Hlabels_exact.
  pose proof (f_equal sail_main_ram Hmemory) as Hram.
  change (image = sys_ram sysf) in Hram.
  unfold scalar_exact_board_tor_complete_execution.
  exists sysf, hf, observations.
  exact (conj Hrun (conj Hobs (conj Hsource
    (conj Hlabels_exact (conj Hempty (conj Hsafe (conj Hfinal (eq_sym Hram)))))))).
Qed.

Theorem scalar_exact_board_tor_complete_execution_from_schedules image rounds :
  let sys := scalar_board_reset_sys 0x80000000 image disk sectors in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  (exists fetch_boundaries fetch_trapped,
    sail_macro_schedule handle scalar_exact_board_tor_fetch_only_input s (board_memory sys)
      rounds fetch_boundaries fetch_trapped (board_memory sys)) ->
  (exists boundaries trapped,
    sail_macro_schedule handle (scalar_exact_board_tor_replay_input image disk sectors)
      s (board_memory sys) rounds boundaries trapped (board_memory sys) /\
    sail_schedule_outcomes handle s (board_memory sys) rounds boundaries scalar_reset_pmp_tor_expected_outcomes /\
    Forall (fun rnd => Forall scalar_pmp_slot16_event_safe (snd rnd)) boundaries /\
    scalar_pmp_slot16_not_tor_locked trapped) ->
  exists boundaries trapped, scalar_exact_board_tor_complete_execution image rounds boundaries trapped.
Proof.
  intros sys s (fetch_boundaries & fetch_trapped & Hfetch)
    (boundaries & trapped & Hrun & Hlabels & Hsafe & Hfinal).
  exists boundaries, trapped.
  exact (scalar_tor_complete_from_schedules image rounds boundaries trapped fetch_boundaries fetch_trapped
    Hfetch Hrun Hlabels Hsafe Hfinal).
Qed.

End TorCompleteReplay.
