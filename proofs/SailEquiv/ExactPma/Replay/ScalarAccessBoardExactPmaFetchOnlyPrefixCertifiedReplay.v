(** * Thread slot 16 safety from a fetch-only prefix through a certified mixed suffix *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM Interface.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness
  ICacheBoundary ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardMachinePmmLegalize
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaObservedFetchOnlyMatchers ScalarAccessBoardExactPmaMmioPrefixOutcomes
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessExactBoardResetPmpTorMixedSchedule.

Import ListNotations.
Open Scope Z_scope.

Section PrefixCertified.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Notation handle := ScalarAccessBoardExactPmaMmioTraceReplay.handle.
Local Notation board_memory := ScalarAccessBoardExactPmaMmioTraceReplay.board_memory.
Local Notation boundary := (scalar_exact_board_machine_pmm_boundary initial_ram disk sectors).
Local Notation replay := (scalar_exact_board_mmio_trace_schedule initial_ram disk sectors).

Theorem scalar_exact_board_replay_fetch_only_prefix_with_certified_mixed_suffix
    fetch_only suffix prefix prefix_boundaries middle middle_mem
    tail tail_boundaries sf memf expected :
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
  exists sysf hf prefix_observations tail_observations,
    replay sys h s (prefix ++ tail) (prefix_boundaries ++ tail_boundaries)
      (prefix_observations ++ tail_observations) sysf hf /\
    map (fun round => macro_boundary_outcome (fst round)) prefix_observations = expected /\
    Forall (fun rnd => snd rnd = []) prefix_observations /\
    boundary sysf hf sf /\ memf = board_memory sysf /\
    Forall (fun rnd => Forall scalar_pmp_slot16_event_safe (snd rnd))
      (prefix_boundaries ++ tail_boundaries) /\ scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros sys h s Hfetch Hsuffix Hprefix Hexpected HprefixSafe HsuffixCert.
  pose proof (scalar_exact_board_strengthen_safe_schedule 0x80000000 fetch_only fetch_only
    s (board_memory sys) prefix prefix_boundaries middle middle_mem (fun _ _ _ Hp => Hp)
    Hprefix HprefixSafe) as HprefixCert.
  destruct (scalar_exact_board_schedule_from_reset_with_slot16_round_certificates
    0x80000000 fetch_only (board_memory sys) prefix prefix_boundaries middle middle_mem HprefixCert)
    as (_ & _ & Hmiddle).
  destruct (scalar_exact_board_schedule_with_slot16_round_certificates
    0x80000000 suffix middle middle_mem tail tail_boundaries sf memf HsuffixCert Hmiddle)
    as (Htail & HtailSafe & Hfinal).
  assert (Hinitial : boundary sys h s).
  { split.
    - split; [apply rt_refl|]. split; [apply icache_byte_matches_ram_empty|].
      apply scalar_exact_board_boundary_from_reset. lia.
    - exact (scalar_exact_board_reset_machine_pmm_disabled 0x80000000). }
  destruct (scalar_exact_board_replay_fetch_only_prefix_with_exact_outcomes initial_ram disk sectors
    fetch_only suffix sys h s prefix prefix_boundaries middle middle_mem
    tail tail_boundaries sf memf expected Hfetch Hsuffix Hprefix Htail Hexpected Hinitial)
    as (sysf & hf & pre & post & Hsteps & Hlabels & Hempty & Hend & Hmemory).
  exists sysf, hf, pre, post.
  refine (conj Hsteps (conj Hlabels (conj Hempty (conj Hend (conj Hmemory (conj _ Hfinal)))))).
  apply Forall_app. exact (conj HprefixSafe HtailSafe).
Qed.
End PrefixCertified.
