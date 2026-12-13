(** * Replay both segments of a Sail run with sampled register inputs *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness MacroScheduleTwoWayReplay
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardExactPmaClockedSourceSchedule
  ScalarAccessBoardExactPmaSourceLabelledPrefixSafety ScalarAccessBoardExactPmaPrefixCertificate
  ScalarAccessExactBoardRelaxedTraceReplay ScalarAccessExactBoardClockedRelaxedCut
  ScalarAccessExactBoardRegisterInput.

Open Scope Z_scope.

Section RegisterReplayCut.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition handle := sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000).
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).
Local Definition observation_labels : list (HartMacroObservation * list BusTxn) -> list HartOutcome :=
  map (fun round => macro_boundary_outcome (fst round)).

Lemma scalar_exact_board_sample_schedule_cut admissible
    s mem inputs rounds sf mf n :
  sail_macro_schedule handle admissible s mem inputs rounds sf mf ->
  let '(sp, _) := sail_prefix_endpoint n s mem rounds in
  let canonical := scalar_exact_board_sample_schedule s inputs rounds in
  firstn n canonical =
    scalar_exact_board_sample_schedule s (firstn n inputs) (firstn n rounds) /\
  skipn n canonical =
    scalar_exact_board_sample_schedule sp (skipn n inputs) (skipn n rounds).
Proof.
  intro Hrun. revert n.
  induction Hrun as [s mem |
    s mem i waiting si mi trace inputs rounds sf mf Hadmit Hstep Hrest IH];
    intros [|n].
  - split; reflexivity.
  - split; reflexivity.
  - split; reflexivity.
  - specialize (IH n). cbn.
    destruct (sail_prefix_endpoint n si mi rounds) as [sp mp].
    destruct IH as (Hfirst & Hrest_inputs).
    split; [now rewrite Hfirst|exact Hrest_inputs].
Qed.

Theorem scalar_exact_board_register_replay_at_schedule_cut admissible
    s mem inputs rounds sf mf sys h n :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors admissible ->
  sail_macro_schedule handle
    (fun i r m => input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
      admissible (scalar_exact_board_register_input r (input_step_no i)) r m)
    s mem inputs rounds sf mf ->
  boundary (sys, h) s mem ->
  let '(sp, mp) := sail_prefix_endpoint n s mem rounds in
  exists canonical sysp hp sysf hf before after,
    Forall2 scalar_board_run_inputs_agree canonical inputs /\
    scalar_exact_board_relaxed_trace_schedule sys h before sysp hp /\
    source_outcome_schedule scalar_exact_board_clocked_source_step (sys, h)
      (firstn n canonical) (observation_labels before) (sysp, hp) /\
    boundary (sysp, hp) sp mp /\
    scalar_exact_board_relaxed_trace_schedule sysp hp after sysf hf /\
    source_outcome_schedule scalar_exact_board_clocked_source_step (sysp, hp)
      (skipn n canonical) (observation_labels after) (sysf, hf) /\
    boundary (sysf, hf) sf mf /\
    sail_schedule_outcomes handle s mem inputs rounds
      (observation_labels before ++ observation_labels after).
Proof.
  intros Hmatch Hrun Hstart.
  destruct (scalar_exact_board_schedule_samples_register_inputs initial_ram disk sectors admissible
    s mem inputs rounds sf mf Hrun) as (canonical & Hsteps & Hclocked).
  pose proof (scalar_exact_board_clocked_relaxed_at_schedule_cut initial_ram disk sectors
    admissible s mem canonical rounds sf mf sys h n Hmatch Hclocked Hstart) as Hcut.
  destruct (sail_prefix_endpoint n s mem rounds) as [sp mp].
  destruct Hcut as (sysp & hp & sysf & hf & before & after &
    Hpre & Hpre_clock & Hmiddle & Hpost & Hpost_clock & Hfinal & Hlabels).
  pose proof (sail_schedule_outcomes_with_agreeing_run_inputs handle
    s mem canonical rounds _ inputs Hlabels Hsteps) as Hactual.
  exists canonical, sysp, hp, sysf, hf, before, after.
  exact (conj Hsteps (conj Hpre (conj Hpre_clock
    (conj Hmiddle (conj Hpost (conj Hpost_clock (conj Hfinal Hactual))))))).
Qed.
End RegisterReplayCut.
