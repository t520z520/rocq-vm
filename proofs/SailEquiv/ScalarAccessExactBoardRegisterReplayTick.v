(** * Register-sampled replay for every policy that always requests a tick *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunBindInversion SailMacro
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness
  MacroScheduleTwoWayReplay DirectRelaxedBoard ScalarAccessBoardExactPmaClockedSourceSchedule
  ScalarAccessExactBoardRegisterInput ScalarAccessExactBoardRegisterReplayBoard
  ScalarAccessExactBoardRelaxedTraceReplay.

Import ListNotations.
Open Scope Z_scope.

Lemma sail_macro_step_tick_policy_ext {B}
    (handle : effect_handler_on (ST.regstate * B)) step_no exit before after
    s mem waiting sf mf trace :
  (forall w, before w = after w) ->
  sail_macro_step handle step_no exit before s mem waiting sf mf trace ->
  sail_macro_step handle step_no exit after s mem waiting sf mf trace.
Proof.
  intros Htick Hrun. unfold sail_macro_step, sail_macro_program in *.
  destruct (sail_run_bind_decompose _ _ _ _ _ _ _ Hrun)
    as (w & middle & run_trace & tick_trace & Hstep & Hclock & ->).
  eapply sail_run_bind; [exact Hstep|].
  now rewrite <- Htick.
Qed.

Local Definition constant_tick_input (i : macro_input) : macro_input :=
  {| input_irqs := input_irqs i;
     input_mtime := input_mtime i;
     input_step_no := input_step_no i;
     input_exit_wait := input_exit_wait i;
     input_tick := fun _ => true |}.

Section RegisterTick.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).
Local Notation admitted := (scalar_exact_board_register_board_replay_case initial_ram disk sectors).

Definition scalar_exact_board_register_board_ticks_once i s mem :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  scalar_exact_board_register_board_admissible initial_ram disk sectors
    (scalar_exact_board_register_input s (input_step_no i)) s mem.

Local Lemma scalar_exact_board_normalize_ticks s mem inputs rounds sf mf :
  sail_macro_schedule handle scalar_exact_board_register_board_ticks_once
    s mem inputs rounds sf mf ->
  sail_macro_schedule handle admitted s mem (map constant_tick_input inputs) rounds sf mf /\
  Forall macro_ticks_once inputs.
Proof.
  induction 1 as [s mem |
    s mem i waiting si mi trace inputs rounds sf mf [Hexit [Htick Hcase]] Hstep Hrest IH].
  - split; constructor.
  - destruct IH as (Hnormalized & Hticks). split; [|now constructor].
    simpl. econstructor; [| |exact Hnormalized].
    + exact (conj Hexit (conj eq_refl Hcase)).
    + eapply sail_macro_step_tick_policy_ext; [exact Htick|exact Hstep].
Qed.

Local Lemma scalar_exact_board_outcomes_with_original_ticks s mem inputs rounds labels :
  Forall macro_ticks_once inputs ->
  sail_schedule_outcomes handle s mem (map constant_tick_input inputs) rounds labels ->
  sail_schedule_outcomes handle s mem inputs rounds labels.
Proof.
  intro Hticks. revert s mem rounds labels.
  induction Hticks as [|i inputs Htick Htail IH]; intros s mem rounds labels Hlabels.
  - inversion Hlabels. constructor.
  - simpl in Hlabels.
    inversion Hlabels as [|s0 m0 j waiting si mi trace tail rs label ls Hstep Hlabel Hrest]; subst.
    econstructor.
    + eapply sail_macro_step_tick_policy_ext; [|exact Hstep].
      intro w. symmetry. exact (Htick w).
    + exact Hlabel.
    + exact (IH _ _ _ _ Hrest).
Qed.

Theorem scalar_exact_board_register_board_replay_ticks_once
    s mem inputs rounds sf mf sys h :
  sail_macro_schedule handle scalar_exact_board_register_board_ticks_once
    s mem inputs rounds sf mf ->
  boundary (sys, h) s mem ->
  exists canonical sysf hf observations,
    let labels := map (fun round => macro_boundary_outcome (fst round)) observations in
    Forall2 scalar_board_run_inputs_agree canonical (map constant_tick_input inputs) /\
    scalar_exact_board_relaxed_trace_schedule sys h observations sysf hf /\
    source_outcome_schedule scalar_exact_board_clocked_source_step (sys, h)
      canonical labels (sysf, hf) /\
    sail_schedule_outcomes handle s mem inputs rounds labels /\
    boundary (sysf, hf) sf mf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf.
Proof.
  intros Hrun Hstart.
  destruct (scalar_exact_board_normalize_ticks s mem inputs rounds sf mf Hrun) as (Hnorm & Hticks).
  destruct (scalar_exact_board_schedule_replays_register_inputs_with_board_cases initial_ram disk sectors
    s mem (map constant_tick_input inputs) rounds sf mf sys h Hnorm Hstart)
    as (canonical & sysf & hf & observations & Hinputs & Htrace & Hsource & Hlabels & Hfinal & Hrelaxed).
  pose proof (scalar_exact_board_outcomes_with_original_ticks s mem inputs rounds _ Hticks Hlabels)
    as Hactual.
  exists canonical, sysf, hf, observations.
  exact (conj Hinputs (conj Htrace (conj Hsource (conj Hactual (conj Hfinal Hrelaxed))))).
Qed.
End RegisterTick.
