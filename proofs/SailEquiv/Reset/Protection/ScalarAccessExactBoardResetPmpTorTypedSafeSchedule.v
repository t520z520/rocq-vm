(** * Exact outcomes and unconditional slot 16 safety for the reset TOR fixture *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge MacroSchedule
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScheduledOutcomeUniqueness
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessExactBoardPmpTorReplayPhases ScalarAccessExactBoardResetPmpTorImage
  ScalarAccessExactBoardResetPmpTorSchedule ScalarAccessExactBoardResetPmpTorTypedSchedule.

Open Scope Z_scope.

Section TorTypedSafety.
Context `{FloatOps}.
Context (disk : gmap Z byte) (sectors : Z).

Local Notation ram := scalar_reset_pmp_tor_image.
Local Notation handle := ScalarAccessExactBoardResetPmpTorSchedule.handle.
Local Notation s0 := ScalarAccessExactBoardResetPmpTorSchedule.s0.
Local Notation mem0 := (ScalarAccessExactBoardResetPmpTorSchedule.mem0 disk sectors).
Local Notation inputs := (scalar_reset_pmp_tor_inputs disk sectors).

Theorem scalar_exact_board_reset_pmp_tor_typed_safe_schedule :
  exists boundaries trapped,
    sail_macro_schedule handle (scalar_exact_board_tor_replay_input ram disk sectors)
      s0 mem0 inputs boundaries trapped mem0 /\
    sail_schedule_outcomes handle s0 mem0 inputs boundaries scalar_reset_pmp_tor_expected_outcomes /\
    Forall (fun boundary => Forall scalar_pmp_slot16_event_safe (snd boundary)) boundaries /\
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
End TorTypedSafety.
