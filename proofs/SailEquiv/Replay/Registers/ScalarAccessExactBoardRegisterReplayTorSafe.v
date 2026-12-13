(** * One synchronized TOR reset replay with exact labels and slot 16 traces *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome SailScheduleDeterminism ScheduledOutcomeUniqueness
  MacroScheduleTwoWayReplay DirectRelaxedBoard ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaClockedSourceSchedule
  ScalarAccessExactBoardRegisterInput ScalarAccessExactBoardRelaxedTraceReplay
  ScalarAccessExactBoardRegisterReplayBeforeInstruction ScalarAccessExactBoardRegisterReplayTor
  ScalarAccessExactBoardRegisterReplaySlot16Schedule
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertificatesFromTraces
  ScalarAccessExactBoardPmpTorReplayPhases ScalarAccessExactBoardPmpTorFetchOnlyPhases
  ScalarAccessExactBoardResetPmpTorImage ScalarAccessExactBoardResetPmpTorSchedule
  ScalarAccessExactBoardResetPmpTorFetchOnlySchedule ScalarAccessExactBoardResetPmpTorTypedSchedule ScalarAccessExactBoardResetPmpTorTypedSafeSchedule
  ScalarAccessExactBoardPmpTorOutcomes.
From RocqVMProofs.SailEquiv Require ScalarAccessBoardExactPmaFetchOnlyReplay.

Open Scope Z_scope.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Section ConcreteTorSafeRegisterReplay.
Context `{FloatOps}.
Context (disk : gmap Z byte) (sectors : Z).

Local Notation ram := scalar_reset_pmp_tor_image.
Local Notation sys0 := (scalar_board_reset_sys 0x80000000 ram disk sectors).
Local Notation s0 := (scalar_configure_exact_board_pma 0x80000000
  (scalar_board_reset_sail_state 0x80000000)).
Local Notation mem0 := (ScalarAccessBoardExactPmaFetchOnlyReplay.board_memory sys0).
Local Notation inputs := (scalar_reset_pmp_tor_inputs disk sectors).
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary ram disk sectors).

Theorem scalar_exact_board_reset_pmp_tor_safe_register_replay :
  exists rounds trapped canonical sysf hf observations,
    let labels := map (fun round => macro_boundary_outcome (fst round)) observations in
    labels = scalar_reset_pmp_tor_expected_outcomes /\
    Forall2 scalar_board_run_inputs_agree canonical inputs /\
    scalar_exact_board_relaxed_trace_schedule sys0 scalar_board_reset_hart observations sysf hf /\
    source_outcome_schedule scalar_exact_board_clocked_source_step (sys0, scalar_board_reset_hart)
      canonical labels (sysf, hf) /\
    sail_schedule_outcomes handle s0 mem0 inputs rounds labels /\
    boundary (sysf, hf) trapped mem0 /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked trapped.
Proof.
  destruct (scalar_exact_board_reset_pmp_tor_fetch_only_schedule disk sectors)
    as (rounds & trapped & Hrun).
  destruct (scalar_exact_board_reset_pmp_tor_typed_safe_schedule disk sectors)
    as (safe_rounds & safe_trapped & Hsafe_run & Hknown_labels & Hsafe_trace & _).
  destruct (sail_macro_schedule_deterministic handle scalar_exact_board_tor_fetch_only_input
    (scalar_exact_board_tor_replay_input ram disk sectors)
    s0 mem0 inputs rounds trapped mem0 safe_rounds safe_trapped mem0 Hrun Hsafe_run)
    as (Hrounds & _ & _).
  subst safe_rounds.
  pose proof (scalar_exact_board_tor_schedule_admits_register_replay ram disk sectors
    s0 mem0 inputs rounds trapped mem0 Hrun) as Hregister.
  pose proof (scalar_exact_board_schedule_certificates_from_slot16_traces 0x80000000
    _ s0 mem0 inputs rounds trapped mem0 Hregister Hsafe_trace) as Hcertificates.
  destruct (scalar_exact_board_register_replay_from_reset_with_slot16_certificates
    ram disk sectors _ inputs rounds trapped mem0
    (scalar_exact_board_register_board_before_instruction_tor_matcher ram disk sectors)
    Hcertificates)
    as (canonical & sysf & hf & observations & Hreplay).
  pose proof Hreplay as (_ & _ & _ & Hactual_labels & _).
  exists rounds, trapped, canonical, sysf, hf, observations.
  split; [|exact Hreplay].
  exact (sail_schedule_outcomes_unique handle s0 mem0 inputs rounds _ _
    Hactual_labels Hknown_labels).
Qed.
End ConcreteTorSafeRegisterReplay.
