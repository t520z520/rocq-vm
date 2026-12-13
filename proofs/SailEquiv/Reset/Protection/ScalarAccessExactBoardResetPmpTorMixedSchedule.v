(** * Compose the actual reset TOR prefix with a certified mixed suffix *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus MacroSchedule SailScheduleDeterminism ScheduledOutcomeUniqueness
  ScalarAccessBoardExactPmaCertifiedMatcherReplay ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessExactBoardPmpTorReplayPhases ScalarAccessBoardExactPmaFetchOnlyReplay
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessExactBoardPmpTorFetchOnlyPhases ScalarAccessExactBoardResetPmpTorImage
  ScalarAccessExactBoardResetPmpTorSchedule ScalarAccessExactBoardResetPmpTorFetchOnlySchedule
  ScalarAccessExactBoardResetPmpTorTypedSafeSchedule ScalarAccessExactBoardResetPmpTorTypedSchedule.

Open Scope Z_scope.

Lemma scalar_exact_board_strengthen_safe_schedule ram_size
    (phase admissible : macro_input -> ST.regstate -> SailPhysicalMemory -> Prop)
    s mem inputs boundaries sf memf :
  let effects := sail_scalar_physical_effects (sail_rva20s64_board_config ram_size) in
  (forall i st m, phase i st m -> admissible i st m) ->
  sail_macro_schedule effects phase s mem inputs boundaries sf memf ->
  Forall (fun rnd => Forall scalar_pmp_slot16_event_safe (snd rnd)) boundaries ->
  sail_macro_schedule effects
    (fun i st m => scalar_pmp_slot16_not_tor_locked st ->
      admissible i st m /\ scalar_pmp_slot16_round_safe ram_size i st m)
    s mem inputs boundaries sf memf.
Proof.
  cbn zeta.
  intros Hadmit Hschedule.
  induction Hschedule as
    [s mem | s mem i waiting si mi trace xs bs last mf Hphase Hrun Hrest IH].
  - intros _. constructor.
  - intro Hsafe.
    inversion Hsafe as [|round rounds Hfirst Htail]; subst.
    econstructor.
    + intro Hslot. split.
      * exact (Hadmit i s mem Hphase).
      * exact (scalar_pmp_slot16_round_safe_from_run ram_size i s mem waiting si mi trace Hrun Hfirst).
    + exact Hrun.
    + exact (IH Htail).
Qed.

Section TorMixedSchedule.
Context `{FloatOps}.
Context (disk : gmap Z byte) (sectors : Z).

Local Notation handle := ScalarAccessBoardExactPmaFetchOnlyReplay.handle.
Local Notation board_memory := ScalarAccessBoardExactPmaFetchOnlyReplay.board_memory.
Local Notation s0 := (scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000)).

Local Definition mixed_certificate
    (admissible : macro_input -> ST.regstate -> SailPhysicalMemory -> Prop) i s m :=
  scalar_pmp_slot16_not_tor_locked s ->
  (scalar_exact_board_tor_fetch_only_input i s m \/ admissible i s m) /\
  scalar_pmp_slot16_round_safe 0x80000000 i s m.

Local Definition tor_prefix_certificate image rounds admissible boundaries trapped : Prop :=
  let sys := scalar_board_reset_sys 0x80000000 image disk sectors in
  sail_macro_schedule handle (mixed_certificate admissible)
    s0 (board_memory sys) rounds boundaries trapped (board_memory sys) /\
  scalar_pmp_slot16_not_tor_locked trapped.

Local Lemma scalar_tor_certified_prefix_from_schedules
    image rounds admissible boundaries trapped fetch_boundaries fetch_trapped :
  let sys := scalar_board_reset_sys 0x80000000 image disk sectors in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_tor_fetch_only_input
    s (board_memory sys) rounds fetch_boundaries fetch_trapped (board_memory sys) ->
  sail_macro_schedule handle (scalar_exact_board_tor_replay_input image disk sectors)
    s (board_memory sys) rounds boundaries trapped (board_memory sys) ->
  Forall (fun rnd => Forall scalar_pmp_slot16_event_safe (snd rnd)) boundaries ->
  scalar_pmp_slot16_not_tor_locked trapped ->
  tor_prefix_certificate image rounds admissible boundaries trapped.
Proof.
  intros sys s Hfetch Hrun Hsafe Hfinal.
  destruct (sail_macro_schedule_deterministic handle
    scalar_exact_board_tor_fetch_only_input (scalar_exact_board_tor_replay_input image disk sectors)
    s (board_memory sys) rounds fetch_boundaries fetch_trapped (board_memory sys)
    boundaries trapped (board_memory sys) Hfetch Hrun) as (Hbs & Htrap & _).
  subst fetch_boundaries fetch_trapped.
  split; [|exact Hfinal].
  exact (scalar_exact_board_strengthen_safe_schedule 0x80000000
    scalar_exact_board_tor_fetch_only_input
    (fun i s m => scalar_exact_board_tor_fetch_only_input i s m \/ admissible i s m)
    s (board_memory sys) rounds boundaries trapped (board_memory sys)
    (fun _ _ _ Hphase => or_introl Hphase) Hfetch Hsafe).
Qed.

Theorem scalar_exact_board_tor_certified_prefix_from_schedules image rounds admissible :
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
  exists boundaries trapped, tor_prefix_certificate image rounds admissible boundaries trapped.
Proof.
  intros sys s (fetch_boundaries & fetch_trapped & Hfetch)
    (boundaries & trapped & Hrun & _ & Hsafe & Hfinal).
  exists boundaries, trapped.
  exact (scalar_tor_certified_prefix_from_schedules image rounds admissible boundaries trapped
    fetch_boundaries fetch_trapped Hfetch Hrun Hsafe Hfinal).
Qed.

Theorem scalar_exact_board_prepend_fetch_only_certified_schedule admissible
    s mem prefix boundaries trapped middle_mem tail_inputs tail_boundaries sf memf :
  sail_macro_schedule handle (mixed_certificate admissible)
    s mem prefix boundaries trapped middle_mem ->
  sail_macro_schedule handle
    (fun i s m => scalar_pmp_slot16_not_tor_locked s ->
      admissible i s m /\ scalar_pmp_slot16_round_safe 0x80000000 i s m)
    trapped middle_mem tail_inputs tail_boundaries sf memf ->
  sail_macro_schedule handle (mixed_certificate admissible)
    s mem (prefix ++ tail_inputs) (boundaries ++ tail_boundaries) sf memf.
Proof.
  intros Hprefix Hsuffix.
  apply (scalar_exact_board_mmio_macro_schedule_append (mixed_certificate admissible)
    s mem prefix boundaries trapped middle_mem tail_inputs tail_boundaries sf memf Hprefix).
  clear Hprefix.
  induction Hsuffix as
    [s' mem' | s' mem' i waiting si mi trace xs bs last mf Hround Hrun Hrest IH].
  - constructor.
  - econstructor; [|exact Hrun|exact IH].
    intro Hslot. destruct (Hround Hslot) as [Hadmit Hsafe].
    exact (conj (or_intror Hadmit) Hsafe).
Qed.
End TorMixedSchedule.
