(** * Replay a covered generated finite schedule on the concrete source board *)
From Stdlib Require Import List Relations Relation_Operators.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism SailRunBindInversion
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule RamWriteAdapter ScalarAccessBoardBoundary
  ScalarAccessBoardBoundaryComposition DirectRelaxedBoard.

Import ListNotations.

Section BoardReplay.
Context `{FloatOps} (board : VirtBoardConfig).

Local Definition board_memory sys :=
  mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Local Definition board_effects := sail_scalar_physical_effects board.

Local Lemma scalar_board_run_with_clock_policy step_no exit_wait tick s b waiting s' b' trace :
  (forall waiting, tick waiting = true) ->
  sail_macro_step board_effects step_no exit_wait (fun _ => true) s b waiting s' b' trace ->
  sail_macro_step board_effects step_no exit_wait tick s b waiting s' b' trace.
Proof.
  unfold sail_macro_step, sail_macro_program.
  intros Htick Hrun. apply sail_run_bind_decompose in Hrun.
  destruct Hrun as (result & middle & before & after & Hmain & Hclock & ->).
  eapply sail_run_bind; [exact Hmain|]. now rewrite Htick.
Qed.

(** The generated schedule fixes each boundary's waiting flag, register
    state, physical memory and trace. Each source link supplies its
    platform execution and the shared invariant at that same boundary. *)
Inductive scalar_board_realizes_sail_schedule :
    SysState -> HartState -> ST.regstate ->
    list macro_input -> list (bool * ST.regstate * SailPhysicalMemory * list SailEvent) ->
    SysState -> HartState -> Prop :=
| ScalarBoardReplayDone sys h s :
    scalar_board_realizes_sail_schedule sys h s [] [] sys h
| ScalarBoardReplayNext sys h s i waiting sys1 h1 s1 trace inputs boundaries sysf hf :
    scalar_board_macro_execution board (input_step_no i) sys h s sys1 h1 s1 ->
    sail_macro_step board_effects (input_step_no i) (input_exit_wait i) (input_tick i)
      s (board_memory sys) waiting s1 (board_memory sys1) trace ->
    R_scalar_board_boundary sys1 h1 s1 ->
    scalar_board_realizes_sail_schedule sys1 h1 s1 inputs boundaries sysf hf ->
    scalar_board_realizes_sail_schedule sys h s (i :: inputs)
      ((waiting, s1, board_memory sys1, trace) :: boundaries) sysf hf.

Theorem scalar_board_replay_has_source_schedule sys h s inputs boundaries sysf hf :
  scalar_board_realizes_sail_schedule sys h s inputs boundaries sysf hf ->
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sysf.
Proof.
  induction 1 as [sys h s | sys h s i waiting sys1 h1 s1 trace inputs boundaries sysf hf
    Hstep _ _ _ IH].
  - apply rt_refl.
  - eapply rt_trans; [exact (scalar_macro_execution_schedule _ _ _ _ _ _ _ _ Hstep)|exact IH].
Qed.

(** Discharge only one-step instruction coverage to match an externally
    supplied actual Sail run, with its exact traces at every boundary. *)
Theorem realize_covered_sail_board_schedule_with_invariant admissible
    (invariant : SysState -> HartState -> ST.regstate -> Prop)
    (match_one : forall i sys h s waiting s' mem' trace,
      R_scalar_board_boundary sys h s -> invariant sys h s ->
      admissible i s (board_memory sys) ->
      sail_macro_step board_effects (input_step_no i) (input_exit_wait i) (input_tick i)
        s (board_memory sys) waiting s' mem' trace ->
      input_exit_wait i = false /\ macro_ticks_once i /\
      exists sys1 h1 s1,
        scalar_board_macro_execution board (input_step_no i) sys h s sys1 h1 s1 /\
        invariant sys1 h1 s1)
    s mem inputs boundaries sf memf :
  sail_macro_schedule board_effects admissible s mem inputs boundaries sf memf ->
  forall sys h, mem = board_memory sys -> R_scalar_board_boundary sys h s -> invariant sys h s ->
  exists sysf hf,
    scalar_board_realizes_sail_schedule sys h s inputs boundaries sysf hf /\
    R_scalar_board_boundary sysf hf sf /\ invariant sysf hf sf /\ memf = board_memory sysf.
Proof.
  induction 1 as [s mem | s mem i waiting s1 mem1 trace inputs boundaries sf memf
    Hadmissible Hrun Htail IH]; intros sys h Hmem Hrel Hinvariant.
  - exists sys, h. split; [constructor|]. split; [exact Hrel|now split].
  - subst mem.
    destruct (match_one i sys h s waiting s1 mem1 trace Hrel Hinvariant Hadmissible Hrun)
      as (Hexit & Htick & sys1 & h1 & matched & Hmacro & Hinv1).
    pose proof (scalar_macro_execution_sail _ _ _ _ _ _ _ _ Hmacro)
      as (wait' & trace' & Hcanonical).
    assert (Hmatching : sail_macro_step board_effects (input_step_no i) (input_exit_wait i)
        (input_tick i) s (board_memory sys) wait' matched (board_memory sys1) trace').
    { rewrite Hexit. now apply scalar_board_run_with_clock_policy. }
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hmatching)
      as (Hwait & Hmatched & Hmemory & Htrace).
    subst wait' matched trace'.
    pose proof (scalar_macro_execution_boundary _ _ _ _ _ _ _ _ Hmacro Hrel) as Hrel1.
    destruct (IH sys1 h1 Hmemory Hrel1 Hinv1) as (sysf & hf & Hsource & Hfinal & Hinvf & Hfinal_mem).
    exists sysf, hf. split; [|now split].
    rewrite Hmemory in Hrun |- *.
    exact (ScalarBoardReplayNext sys h s i waiting sys1 h1 s1 trace inputs boundaries sysf hf
      Hmacro Hrun Hrel1 Hsource).
Qed.

Theorem realize_covered_sail_board_schedule admissible
    (match_one : forall i sys h s waiting s' mem' trace,
      R_scalar_board_boundary sys h s ->
      admissible i s (board_memory sys) ->
      sail_macro_step board_effects (input_step_no i) (input_exit_wait i) (input_tick i)
        s (board_memory sys) waiting s' mem' trace ->
      input_exit_wait i = false /\ macro_ticks_once i /\
      exists sys1 h1 s1, scalar_board_macro_execution board (input_step_no i) sys h s sys1 h1 s1)
    s mem inputs boundaries sf memf :
  sail_macro_schedule board_effects admissible s mem inputs boundaries sf memf ->
  forall sys h, mem = board_memory sys -> R_scalar_board_boundary sys h s ->
  exists sysf hf,
    scalar_board_realizes_sail_schedule sys h s inputs boundaries sysf hf /\
    R_scalar_board_boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros Hschedule sys h Hmem Hrel.
  assert (Hmatch : forall i sys0 h0 s0 waiting s' mem' trace,
    R_scalar_board_boundary sys0 h0 s0 -> True ->
    admissible i s0 (board_memory sys0) ->
    sail_macro_step board_effects (input_step_no i) (input_exit_wait i) (input_tick i)
      s0 (board_memory sys0) waiting s' mem' trace ->
    input_exit_wait i = false /\ macro_ticks_once i /\
    exists sys1 h1 s1,
      scalar_board_macro_execution board (input_step_no i) sys0 h0 s0 sys1 h1 s1 /\ True).
  { intros i sys0 h0 s0 waiting s' mem' trace Hrel0 _ Hadm Hrun.
    destruct (match_one i sys0 h0 s0 waiting s' mem' trace Hrel0 Hadm Hrun)
      as (Hexit & Htick & sys1 & h1 & s1 & Hmacro).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, s1. now split. }
  destruct (realize_covered_sail_board_schedule_with_invariant admissible (fun _ _ _ => True)
    Hmatch s mem inputs boundaries sf memf Hschedule sys h Hmem Hrel I)
    as (sysf & hf & Hreplay & Hfinal & _ & Hfinal_mem).
  exists sysf, hf. split; [exact Hreplay|now split].
Qed.

Theorem scalar_board_replay_has_relaxed_source_schedule sys h s inputs boundaries sysf hf :
  vb_sail_profile board = true ->
  scalar_board_realizes_sail_schedule sys h s inputs boundaries sysf hf ->
  clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf.
Proof.
  intros Hprofile Hreplay. apply sail_board_silent_schedule_in_relaxed_board; [exact Hprofile|].
  now apply (scalar_board_replay_has_source_schedule sys h s inputs boundaries sysf hf).
Qed.
End BoardReplay.
