(** * Replay a supplied Sail schedule with a caller-provided board boundary *)
From Stdlib Require Import List Relations Relation_Operators.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule RamWriteAdapter
  ScalarAccessBoardReplay DirectRelaxedBoard.

Import ListNotations.

Section RelatedBoardReplay.
Context `{FloatOps} (board : VirtBoardConfig).
Context (related : SysState -> HartState -> ST.regstate -> Prop).

Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition board_effects := sail_scalar_physical_effects board.

(** Each link retains the actual generated step and its complete boundary
    observation alongside the source schedule and the related endpoint. *)
Inductive scalar_board_related_sail_replay :
    SysState -> HartState -> ST.regstate ->
    list macro_input -> list (bool * ST.regstate * SailPhysicalMemory * list SailEvent) ->
    SysState -> HartState -> Prop :=
| ScalarBoardRelatedReplayDone sys h s :
    scalar_board_related_sail_replay sys h s [] [] sys h
| ScalarBoardRelatedReplayNext sys h s i waiting sys1 h1 s1 trace inputs boundaries sysf hf :
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys1 ->
    sail_macro_step board_effects (input_step_no i) (input_exit_wait i) (input_tick i)
      s (board_memory sys) waiting s1 (board_memory sys1) trace ->
    related sys1 h1 s1 ->
    scalar_board_related_sail_replay sys1 h1 s1 inputs boundaries sysf hf ->
    scalar_board_related_sail_replay sys h s (i :: inputs)
      ((waiting, s1, board_memory sys1, trace) :: boundaries) sysf hf.

Theorem scalar_board_related_replay_has_source_schedule sys h s inputs boundaries sysf hf :
  scalar_board_related_sail_replay sys h s inputs boundaries sysf hf ->
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sysf.
Proof.
  induction 1 as [sys h s | sys h s i waiting sys1 h1 s1 trace inputs boundaries sysf hf
    Hstep _ _ _ IH].
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

(** Per-instruction matching may use the canonical tick policy. Determinism
    identifies its endpoint and trace with those of the supplied Sail run. *)
Theorem realize_covered_sail_board_schedule_related admissible
    (match_one : forall i sys h s waiting s' mem' trace,
      related sys h s ->
      admissible i s (board_memory sys) ->
      sail_macro_step board_effects (input_step_no i) (input_exit_wait i) (input_tick i)
        s (board_memory sys) waiting s' mem' trace ->
      input_exit_wait i = false /\ macro_ticks_once i /\
      exists sys1 h1 s1 waiting1 trace1,
        clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys1 /\
        sail_macro_step board_effects (input_step_no i) false (fun _ => true)
          s (board_memory sys) waiting1 s1 (board_memory sys1) trace1 /\
        related sys1 h1 s1)
    s mem inputs boundaries sf memf :
  sail_macro_schedule board_effects admissible s mem inputs boundaries sf memf ->
  forall sys h, mem = board_memory sys -> related sys h s ->
  exists sysf hf,
    scalar_board_related_sail_replay sys h s inputs boundaries sysf hf /\
    related sysf hf sf /\ memf = board_memory sysf.
Proof.
  induction 1 as [s mem | s mem i waiting s1 mem1 trace inputs boundaries sf memf
    Hadmissible Hrun Htail IH]; intros sys h Hmem Hrel.
  - exists sys, h. split; [constructor|now split].
  - subst mem.
    destruct (match_one i sys h s waiting s1 mem1 trace Hrel Hadmissible Hrun)
      as (Hexit & Htick & sys1 & h1 & matched & waiting1 & trace1 & Hsource & Hcanonical & Hrel1).
    assert (Hmatching : sail_macro_step board_effects (input_step_no i) (input_exit_wait i)
        (input_tick i) s (board_memory sys) waiting1 matched (board_memory sys1) trace1).
    { rewrite Hexit. now apply ScalarAccessBoardReplay.scalar_board_run_with_clock_policy. }
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hmatching)
      as (Hwait & Hmatched & Hmemory & Htrace).
    subst waiting1 matched trace1.
    destruct (IH sys1 h1 Hmemory Hrel1) as (sysf & hf & Hreplay & Hfinal & Hfinal_mem).
    exists sysf, hf. split; [|now split].
    rewrite Hmemory in Hrun |- *.
    exact (ScalarBoardRelatedReplayNext sys h s i waiting sys1 h1 s1 trace inputs boundaries sysf hf
      Hsource Hrun Hrel1 Hreplay).
Qed.

Theorem scalar_board_related_replay_has_relaxed_source_schedule sys h s inputs boundaries sysf hf :
  vb_sail_profile board = true ->
  scalar_board_related_sail_replay sys h s inputs boundaries sysf hf ->
  clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf.
Proof.
  intros Hprofile Hreplay. apply sail_board_silent_schedule_in_relaxed_board; [exact Hprofile|].
  now apply (scalar_board_related_replay_has_source_schedule sys h s inputs boundaries sysf hf).
Qed.
End RelatedBoardReplay.
