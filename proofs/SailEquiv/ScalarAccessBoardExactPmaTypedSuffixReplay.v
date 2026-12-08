(** * Replay exact typed outcomes across a safe RAM prefix and mixed suffix *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaObservedFetchOnlyMatchers ScalarAccessBoardExactPmaMmioSuffixOutcomes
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

Theorem scalar_exact_board_replay_fetch_only_prefix_with_typed_certified_suffix
    fetch_only suffix prefix prefix_boundaries middle middle_mem
    tail tail_boundaries sf memf expected expected_tail :
  let sys := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  scalar_exact_board_fetch_only_outcome_matcher initial_ram disk sectors fetch_only ->
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors suffix ->
  sail_macro_schedule handle fetch_only s (board_memory sys)
    prefix prefix_boundaries middle middle_mem ->
  sail_schedule_outcomes handle s (board_memory sys) prefix prefix_boundaries expected ->
  Forall (fun rnd => Forall scalar_pmp_slot16_event_safe (snd rnd)) prefix_boundaries ->
  sail_macro_schedule handle
    (fun i st m => scalar_pmp_slot16_not_tor_locked st ->
      suffix i st m /\ scalar_pmp_slot16_round_safe 0x80000000 i st m)
    middle middle_mem tail tail_boundaries sf memf ->
  sail_schedule_outcomes handle middle middle_mem tail tail_boundaries expected_tail ->
  exists sysf hf prefix_observations tail_observations,
    replay sys h s (prefix ++ tail) (prefix_boundaries ++ tail_boundaries)
      (prefix_observations ++ tail_observations) sysf hf /\
    map (fun round => macro_boundary_outcome (fst round)) prefix_observations = expected /\
    map (fun round => macro_boundary_outcome (fst round)) tail_observations = expected_tail /\
    Forall (fun rnd => snd rnd = []) prefix_observations /\
    boundary sysf hf sf /\ memf = board_memory sysf /\
    Forall (fun rnd => Forall scalar_pmp_slot16_event_safe (snd rnd))
      (prefix_boundaries ++ tail_boundaries) /\ scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros sys h s Hfetch Hsuffix Hprefix Hexpected HprefixSafe HsuffixCert HexpectedTail.
  destruct (scalar_exact_board_replay_fetch_only_prefix_with_certified_mixed_suffix initial_ram disk sectors
    fetch_only suffix prefix prefix_boundaries middle middle_mem tail tail_boundaries sf memf expected
    Hfetch Hsuffix Hprefix Hexpected HprefixSafe HsuffixCert)
    as (sysf & hf & pre & post & Hsteps & Hlabels & Hempty & Hend & Hmemory & Hsafe & Hfinal).
  assert (HexpectedLength : length expected = length prefix).
  { clear - Hexpected. induction Hexpected; [reflexivity|cbn; now f_equal]. }
  assert (Hobs : length pre = length prefix).
  { rewrite <- HexpectedLength, <- Hlabels. symmetry. apply map_length. }
  pose proof (scalar_exact_board_mmio_suffix_outcomes_are_exact initial_ram disk sectors
    fetch_only sys h s prefix tail prefix_boundaries tail_boundaries pre post sysf hf middle middle_mem
    expected expected_tail Hsteps Hobs Hprefix Hexpected HexpectedTail) as HlabelsTail.
  exists sysf, hf, pre, post.
  exact (conj Hsteps (conj Hlabels (conj HlabelsTail (conj Hempty
    (conj Hend (conj Hmemory (conj Hsafe Hfinal))))))).
Qed.
End PrefixCertified.
