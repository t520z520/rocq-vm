(** * Exact architectural outcomes of the source execution of the reset TOR image *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus MacroSchedule
  SeqMacroOutcome ScheduledOutcomeUniqueness ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaCertifiedMatcherReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessPmpSlot16
  ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessExactBoardPmpTorReplayPhases
  ScalarAccessExactBoardPmpTorOutcomes ScalarAccessExactBoardResetPmpTorImage
  ScalarAccessExactBoardResetPmpTorSchedule ScalarAccessExactBoardResetPmpTorTypedSchedule.

Import ListNotations.
Open Scope Z_scope.

Section TorSource.
Context `{FloatOps}.
Context (disk : gmap Z byte) (sectors : Z).

Local Notation handle := ScalarAccessBoardExactPmaCertifiedMatcherReplay.handle.
Local Notation board_memory := ScalarAccessBoardExactPmaCertifiedMatcherReplay.board_memory.

Local Lemma scalar_tor_source_from_typed_schedule image inputs boundaries trapped outcomes :
  let sys := scalar_board_reset_sys 0x80000000 image disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle
    (fun i s m => scalar_pmp_slot16_not_tor_locked s ->
      scalar_exact_board_tor_replay_input image disk sectors i s m /\
      scalar_pmp_slot16_round_safe 0x80000000 i s m)
    s (board_memory sys) inputs boundaries trapped (board_memory sys) ->
  sail_schedule_outcomes handle s (board_memory sys) inputs boundaries outcomes ->
  exists sysf hf observations,
    scalar_exact_board_source_labelled_schedule sys h observations sysf hf /\
    map (fun round => macro_boundary_outcome (fst round)) observations = outcomes /\
    sys_ram sysf = image.
Proof.
  intros sys h s Hschedule Houtcomes.
  destruct (scalar_exact_board_replay_mmio_from_reset_with_certified_matcher image disk sectors
    (scalar_exact_board_tor_replay_input image disk sectors) inputs boundaries trapped
    (board_memory sys) (scalar_exact_board_tor_replay_matcher image disk sectors) Hschedule)
    as (sysf & hf & observations & Htrace & Hobserved & _ & _ & Hmemory & _).
  exists sysf, hf, observations.
  split.
  - exact (scalar_exact_board_mmio_trace_schedule_projects_source _ _ _ _ _ _ _ _ _ _ _ Htrace).
  - split.
    + exact (sail_schedule_outcomes_unique handle s (board_memory sys) inputs boundaries
        _ outcomes Hobserved Houtcomes).
    + pose proof (f_equal sail_main_ram Hmemory) as Hram.
      change (image = sys_ram sysf) in Hram.
      now symmetry.
Qed.

Theorem scalar_exact_board_reset_pmp_tor_typed_source_replay :
  exists sysf hf observations,
    scalar_exact_board_source_labelled_schedule
      (scalar_board_reset_sys 0x80000000 scalar_reset_pmp_tor_image disk sectors)
      scalar_board_reset_hart observations sysf hf /\
    map (fun round => macro_boundary_outcome (fst round)) observations =
      [HRetired; HRetired; HRetired; HRetired; HRetired;
       HTrap false (exception_code ExcIllegalInstr) (Z_to_bv 64 0x3a002073)] /\
    sys_ram sysf = scalar_reset_pmp_tor_image.
Proof.
  destruct (scalar_exact_board_reset_pmp_tor_typed_schedule disk sectors)
    as (boundaries & trapped & Hschedule & Houtcomes).
  rewrite <- scalar_tor_denied_probe_tval.
  exact (scalar_tor_source_from_typed_schedule scalar_reset_pmp_tor_image
    (scalar_reset_pmp_tor_inputs disk sectors) boundaries trapped
    scalar_reset_pmp_tor_expected_outcomes Hschedule Houtcomes).
Qed.
End TorSource.
