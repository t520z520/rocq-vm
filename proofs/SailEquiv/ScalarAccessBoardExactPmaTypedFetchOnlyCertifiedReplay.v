(** * Align typed and fetch-only prefix witnesses before replaying a certified suffix *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM Interface.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness SailScheduleDeterminism
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaMmioTraceReplay ScalarAccessBoardExactPmaObservedFetchOnlyMatchers
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessBoardExactPmaFetchOnlyPrefixCertifiedReplay.

Import ListNotations.
Open Scope Z_scope.

Section PrefixCertified.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Notation handle := ScalarAccessBoardExactPmaMmioTraceReplay.handle.
Local Notation board_memory := ScalarAccessBoardExactPmaMmioTraceReplay.board_memory.
Local Notation boundary := (scalar_exact_board_machine_pmm_boundary initial_ram disk sectors).
Local Notation replay := (scalar_exact_board_mmio_trace_schedule initial_ram disk sectors).

Theorem scalar_exact_board_replay_typed_fetch_only_prefix_with_certified_suffix
    fetch_only typed suffix prefix fetch_boundaries middle middle_mem
    typed_boundaries typed_middle typed_mem tail tail_boundaries sf memf expected :
  let sys := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  scalar_exact_board_fetch_only_outcome_matcher initial_ram disk sectors fetch_only ->
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors suffix ->
  sail_macro_schedule handle fetch_only s (board_memory sys)
    prefix fetch_boundaries middle middle_mem ->
  sail_macro_schedule handle typed s (board_memory sys)
    prefix typed_boundaries typed_middle typed_mem ->
  sail_schedule_outcomes handle s (board_memory sys) prefix typed_boundaries expected ->
  Forall (fun rnd => Forall scalar_pmp_slot16_event_safe (snd rnd)) typed_boundaries ->
  sail_macro_schedule handle
    (fun i st m => scalar_pmp_slot16_not_tor_locked st ->
      suffix i st m /\ scalar_pmp_slot16_round_safe 0x80000000 i st m)
    middle middle_mem tail tail_boundaries sf memf ->
  exists sysf hf prefix_observations tail_observations,
    replay sys h s (prefix ++ tail) (fetch_boundaries ++ tail_boundaries)
      (prefix_observations ++ tail_observations) sysf hf /\
    map (fun round => macro_boundary_outcome (fst round)) prefix_observations = expected /\
    Forall (fun rnd => snd rnd = []) prefix_observations /\
    boundary sysf hf sf /\ memf = board_memory sysf /\
    Forall (fun rnd => Forall scalar_pmp_slot16_event_safe (snd rnd))
      (fetch_boundaries ++ tail_boundaries) /\ scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros sys h s Hfetch Hsuffix Hprefix Htyped Hexpected HprefixSafe HsuffixCert.
  destruct (sail_macro_schedule_deterministic handle fetch_only typed s (board_memory sys) prefix
      fetch_boundaries middle middle_mem typed_boundaries typed_middle typed_mem Hprefix Htyped)
    as (Hboundaries & _ & _).
  subst typed_boundaries.
  exact (scalar_exact_board_replay_fetch_only_prefix_with_certified_mixed_suffix initial_ram disk sectors
    fetch_only suffix prefix fetch_boundaries middle middle_mem tail tail_boundaries sf memf expected
    Hfetch Hsuffix Hprefix Hexpected HprefixSafe HsuffixCert).
Qed.
End PrefixCertified.
