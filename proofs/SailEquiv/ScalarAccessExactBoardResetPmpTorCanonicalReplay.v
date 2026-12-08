(** * Canonical reset instances of the complete and mixed TOR replay bridges *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MacroSchedule ScheduledOutcomeUniqueness SailScalarPhysicalBus
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessExactBoardPmpTorReplayPhases ScalarAccessExactBoardPmpTorFetchOnlyPhases
  ScalarAccessExactBoardResetPmpTorImage ScalarAccessExactBoardResetPmpTorSchedule
  ScalarAccessExactBoardResetPmpTorTypedSchedule ScalarAccessExactBoardResetPmpTorFetchOnlySchedule
  ScalarAccessBoardExactPmaFetchOnlyReplay ScalarAccessExactBoardResetPmpTorCompleteReplay
  ScalarAccessExactBoardResetPmpTorMixedSchedule.

Open Scope Z_scope.

Section TorCanonicalReplay.
Context `{FloatOps}.
Context (disk : gmap Z byte) (sectors : Z).

Local Notation ram := scalar_reset_pmp_tor_image.
Local Notation handle := ScalarAccessBoardExactPmaFetchOnlyReplay.handle.
Local Notation board_memory := ScalarAccessBoardExactPmaFetchOnlyReplay.board_memory.
Local Notation s0 := (scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000)).
Local Notation mem0 := (board_memory (scalar_board_reset_sys 0x80000000 ram disk sectors)).
Local Notation inputs := (scalar_reset_pmp_tor_inputs disk sectors).

Local Opaque scalar_reset_pmp_tor_image scalar_board_reset_sys scalar_board_reset_sail_state
  scalar_configure_exact_board_pma sail_scalar_physical_effects sail_rva20s64_board_config
  scalar_exact_board_tor_replay_input scalar_exact_board_tor_fetch_only_input.

Local Lemma scalar_tor_canonical_typed_safe :
  exists boundaries trapped,
    sail_macro_schedule handle (scalar_exact_board_tor_replay_input ram disk sectors)
      s0 mem0 inputs boundaries trapped mem0 /\
    sail_schedule_outcomes handle s0 mem0 inputs boundaries scalar_reset_pmp_tor_expected_outcomes /\
    Forall (fun rnd => Forall scalar_pmp_slot16_event_safe (snd rnd)) boundaries /\
    scalar_pmp_slot16_not_tor_locked trapped.
Proof.
  destruct (scalar_exact_board_reset_pmp_tor_typed_schedule disk sectors)
    as (boundaries & trapped & Hschedule & Hlabels).
  destruct (scalar_exact_board_schedule_from_reset_with_slot16_round_certificates
    0x80000000 (scalar_exact_board_tor_replay_input ram disk sectors)
    mem0 inputs boundaries trapped mem0 Hschedule) as (Hrun & Hsafe & Hfinal).
  exists boundaries, trapped.
  exact (conj Hrun (conj Hlabels (conj Hsafe Hfinal))).
Qed.


Theorem scalar_exact_board_reset_pmp_tor_complete_replay :
  exists boundaries trapped,
    scalar_exact_board_tor_complete_execution disk sectors ram inputs boundaries trapped.
Proof.
  exact (scalar_exact_board_tor_complete_execution_from_schedules disk sectors ram inputs
    (scalar_exact_board_reset_pmp_tor_fetch_only_schedule disk sectors) scalar_tor_canonical_typed_safe).
Qed.

Theorem scalar_exact_board_reset_pmp_tor_certified_prefix admissible :
  exists boundaries trapped,
    sail_macro_schedule handle
      (fun i st m => scalar_pmp_slot16_not_tor_locked st ->
        (scalar_exact_board_tor_fetch_only_input i st m \/ admissible i st m) /\
        scalar_pmp_slot16_round_safe 0x80000000 i st m)
      s0 mem0 inputs boundaries trapped mem0 /\
    scalar_pmp_slot16_not_tor_locked trapped.
Proof.
  exact (scalar_exact_board_tor_certified_prefix_from_schedules disk sectors ram inputs admissible
    (scalar_exact_board_reset_pmp_tor_fetch_only_schedule disk sectors) scalar_tor_canonical_typed_safe).
Qed.
End TorCanonicalReplay.
