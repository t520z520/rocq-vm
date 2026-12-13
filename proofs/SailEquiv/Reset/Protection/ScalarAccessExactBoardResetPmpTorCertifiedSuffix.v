(** * Replay a certified mixed suffix after the concrete reset TOR probe *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM Interface.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SeqMacroOutcome
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaMmioTraceReplay ScalarAccessBoardExactPmaObservedFetchOnlyMatchers
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  SailScalarPhysicalBus ScalarAccessExactBoardPmpTorReplayPhases ScalarAccessExactBoardPmpTorFetchOnlyPhases
  ScalarAccessExactBoardResetPmpTorImage ScalarAccessExactBoardResetPmpTorSchedule
  ScalarAccessExactBoardResetPmpTorTypedSchedule ScalarAccessBoardExactPmaTypedFetchOnlyCertifiedReplay.

Import ListNotations.
Open Scope Z_scope.

Section PrefixCertified.
Context `{FloatOps}.
Context (disk : gmap Z byte) (sectors : Z).

Local Notation initial_ram := scalar_reset_pmp_tor_image.
Local Notation prefix := (scalar_reset_pmp_tor_inputs disk sectors).

Local Notation handle := ScalarAccessBoardExactPmaMmioTraceReplay.handle.
Local Notation board_memory := ScalarAccessBoardExactPmaMmioTraceReplay.board_memory.
Local Notation boundary := (scalar_exact_board_machine_pmm_boundary initial_ram disk sectors).
Local Notation replay := (scalar_exact_board_mmio_trace_schedule initial_ram disk sectors).

Local Opaque scalar_reset_pmp_tor_image scalar_board_reset_sys scalar_board_reset_sail_state
  scalar_configure_exact_board_pma sail_scalar_physical_effects sail_rva20s64_board_config
  scalar_exact_board_tor_replay_input scalar_exact_board_tor_fetch_only_input.

Theorem scalar_exact_board_reset_pmp_tor_with_certified_suffix
    suffix prefix_boundaries middle tail tail_boundaries sf memf :
  let sys := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors suffix ->
  sail_macro_schedule handle scalar_exact_board_tor_fetch_only_input s (board_memory sys)
    prefix prefix_boundaries middle (board_memory sys) ->
  sail_macro_schedule handle
    (fun i st m => scalar_pmp_slot16_not_tor_locked st ->
      suffix i st m /\ scalar_pmp_slot16_round_safe 0x80000000 i st m)
    middle (board_memory sys) tail tail_boundaries sf memf ->
  exists sysf hf prefix_observations tail_observations,
    replay sys h s (prefix ++ tail) (prefix_boundaries ++ tail_boundaries)
      (prefix_observations ++ tail_observations) sysf hf /\
    map (fun round => macro_boundary_outcome (fst round)) prefix_observations =
      scalar_reset_pmp_tor_expected_outcomes /\
    Forall (fun rnd => snd rnd = []) prefix_observations /\
    boundary sysf hf sf /\ memf = board_memory sysf /\
    Forall (fun rnd => Forall scalar_pmp_slot16_event_safe (snd rnd))
      (prefix_boundaries ++ tail_boundaries) /\ scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros sys h s Hsuffix Hprefix Htail.
  destruct (scalar_exact_board_reset_pmp_tor_typed_schedule disk sectors)
    as (typed_boundaries & typed_middle & HtypedCert & Hlabels).
  destruct (scalar_exact_board_schedule_from_reset_with_slot16_round_certificates
    0x80000000 (scalar_exact_board_tor_replay_input initial_ram disk sectors) (board_memory sys)
    prefix typed_boundaries typed_middle (board_memory sys) HtypedCert) as (Htyped & Hsafe & _).
  exact (scalar_exact_board_replay_typed_fetch_only_prefix_with_certified_suffix initial_ram disk sectors
    scalar_exact_board_tor_fetch_only_input (scalar_exact_board_tor_replay_input initial_ram disk sectors)
    suffix prefix prefix_boundaries middle (board_memory sys)
    typed_boundaries typed_middle (board_memory sys) tail tail_boundaries sf memf
    scalar_reset_pmp_tor_expected_outcomes
    (scalar_exact_board_tor_fetch_only_matcher initial_ram disk sectors) Hsuffix Hprefix Htyped
    Hlabels Hsafe Htail).
Qed.
End PrefixCertified.
