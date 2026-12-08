(** * Transfer a relaxed invariant along synchronized register schedules *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness BoardMmioTrace
  ScalarAccessBoardExactPmaClockedSourceSchedule
  ScalarAccessExactBoardRegisterReplaySynchronized ScalarAccessExactBoardRelaxedTraceReplay.

Open Scope Z_scope.

Section SynchronizedSafety.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).
Context (invariant : SysState -> HartState -> Prop).
Context (safe : HartOutcome -> list BusTxn -> Prop).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Hypothesis relaxed_round_safe : forall sys h obs middle hm,
  invariant sys h ->
  scalar_exact_board_relaxed_trace_round sys h obs middle hm ->
  invariant middle hm /\
  safe (macro_boundary_outcome obs) (board_mmio_trace board (macro_bus_trace obs)).

Theorem scalar_exact_board_synchronized_register_schedule_safe
    src s mem inputs rounds observations dst sf mf :
  scalar_exact_board_synchronized_register_schedule initial_ram disk sectors
    src s mem inputs rounds observations dst sf mf ->
  invariant (fst src) (snd src) ->
  let labels := map (fun round => macro_boundary_outcome (fst round)) observations in
  sail_schedule_outcomes handle s mem inputs rounds labels /\
  Forall2 safe labels (map snd observations) /\
  scalar_exact_board_clocked_replay_boundary initial_ram disk sectors dst sf mf /\
  invariant (fst dst) (snd dst).
Proof.
  intros Hschedule Hinv labels.
  destruct (scalar_exact_board_synchronized_register_schedule_projects
    initial_ram disk sectors src s mem inputs rounds observations dst sf mf Hschedule)
    as (_ & Hlabels & Htrace & Hfinal).
  assert (Hsafe : Forall2 safe labels (map snd observations) /\
    invariant (fst dst) (snd dst)).
  { unfold labels.
    clear Hschedule Hlabels Hfinal.
    revert Hinv.
    induction Htrace as [sys h |
      sys h obs middle hm tail sysf hf Hround Htail IH]; intro Hinv.
    - split; [constructor|exact Hinv].
    - destruct (relaxed_round_safe _ _ _ _ _ Hinv Hround) as (Hmiddle & Hobs).
      destruct (IH Hmiddle) as (Htail_safe & Hdst).
      split; [now constructor|exact Hdst]. }
  exact (conj Hlabels (conj (proj1 Hsafe) (conj Hfinal (proj2 Hsafe)))).
Qed.
End SynchronizedSafety.
