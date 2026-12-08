(** * Transfer relaxed safety to the matching architectural Sail boundaries *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun RamWriteAdapter SailPhysicalBus
  SailScalarPhysicalBus MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness BoardMmioTrace
  ScalarAccessBoardExactPmaClockedSourceSchedule
  ScalarAccessExactBoardRegisterInput ScalarAccessExactBoardRegisterReplayBoard
  ScalarAccessExactBoardRegisterReplaySynchronized ScalarAccessExactBoardRelaxedTraceReplay.

Open Scope Z_scope.

Section BoundarySafety.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).
Local Notation synchronized := (scalar_exact_board_synchronized_register_schedule initial_ram disk sectors).

Context (invariant : SysState * HartState -> Prop).
Context (source_safe : HartMacroObservation -> Prop).
Context (sail_safe : ST.regstate -> SailPhysicalMemory -> Prop).
Context (round_safe : bool -> ST.regstate -> SailPhysicalMemory -> list SailEvent ->
  HartOutcome -> list BusTxn -> Prop).

Hypothesis relaxed_round_preserves_safety : forall src obs dst,
  invariant src ->
  scalar_exact_board_relaxed_trace_round (fst src) (snd src) obs (fst dst) (snd dst) ->
  invariant dst /\ source_safe obs.

Hypothesis related_source_state_is_safe : forall src s mem,
  invariant src -> boundary src s mem -> sail_safe s mem.

Hypothesis related_sail_round_is_safe : forall src obs waiting s mem trace,
  invariant src -> boundary src s mem -> source_safe obs ->
  round_safe waiting s mem trace (macro_boundary_outcome obs)
    (board_mmio_trace board (macro_bus_trace obs)).

Definition scalar_exact_board_boundary_observation_safe
    (round : bool * ST.regstate * SailPhysicalMemory * list SailEvent)
    (observed : HartMacroObservation * list BusTxn) : Prop :=
  let '(waiting, s, mem, trace) := round in
  round_safe waiting s mem trace (macro_boundary_outcome (fst observed)) (snd observed)
    /\ sail_safe s mem.

Lemma scalar_exact_board_synchronized_schedule_transfers_boundary_safety
    src s mem inputs rounds observations dst sf mf :
  synchronized src s mem inputs rounds observations dst sf mf ->
  invariant src ->
  Forall2 scalar_exact_board_boundary_observation_safe rounds observations /\
  sail_safe s mem /\ sail_safe sf mf /\ invariant dst.
Proof.
  induction 1 as [src s mem Hrelated |
    src s mem i waiting si mi trace obs next inputs rounds observations dst sf mf
    Hrelated Hrun Hsource Hrelaxed Hlabel Hrest IH]; intro Hinv.
  - pose proof (related_source_state_is_safe _ _ _ Hinv Hrelated) as Hsafe.
    split; [constructor|exact (conj Hsafe (conj Hsafe Hinv))].
  - destruct (relaxed_round_preserves_safety _ _ _ Hinv Hrelaxed) as (Hnext & Hsafe_obs).
    destruct (IH Hnext) as (Htail & Hsafe_next & Hsafe_final & Hinv_final).
    assert (Hnext_related : boundary next si mi) by (inversion Hrest; assumption).
    split.
    + constructor; [|exact Htail].
      split; [|exact Hsafe_next].
      exact (related_sail_round_is_safe _ _ _ _ _ _ Hnext Hnext_related Hsafe_obs).
    + exact (conj (related_source_state_is_safe _ _ _ Hinv Hrelated)
        (conj Hsafe_final Hinv_final)).
Qed.

Theorem scalar_exact_board_register_board_boundary_safety
    src s mem inputs rounds sf mf :
  sail_macro_schedule handle
    (scalar_exact_board_register_board_replay_case initial_ram disk sectors)
    s mem inputs rounds sf mf ->
  boundary src s mem ->
  invariant src ->
  exists dst observations,
    Forall2 scalar_exact_board_boundary_observation_safe rounds observations /\
    sail_schedule_outcomes handle s mem inputs rounds
      (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    sail_safe s mem /\ sail_safe sf mf /\ invariant dst /\ boundary dst sf mf.
Proof.
  intros Hrun Hstart Hinv.
  destruct (scalar_exact_board_match_synchronized_register_schedule initial_ram disk sectors
    (scalar_exact_board_register_board_admissible initial_ram disk sectors)
    s mem inputs rounds sf mf (scalar_exact_board_register_board_matcher initial_ram disk sectors)
    Hrun src Hstart) as (dst & observations & Hschedule).
  destruct (scalar_exact_board_synchronized_schedule_transfers_boundary_safety
    src s mem inputs rounds observations dst sf mf Hschedule Hinv)
    as (Hsafe & Hstart_safe & Hfinal_safe & Hinv_final).
  destruct (scalar_exact_board_synchronized_register_schedule_projects initial_ram disk sectors
    src s mem inputs rounds observations dst sf mf Hschedule)
    as (_ & Hlabels & _ & Hboundary).
  exists dst, observations.
  exact (conj Hsafe (conj Hlabels (conj Hstart_safe
    (conj Hfinal_safe (conj Hinv_final Hboundary))))).
Qed.
End BoundarySafety.
