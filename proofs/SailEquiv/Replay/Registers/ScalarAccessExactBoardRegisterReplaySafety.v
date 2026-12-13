(** * Transfer a relaxed invariant to Sail rounds with sampled register inputs *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardExactPmaClockedSourceSchedule
  ScalarAccessExactBoardRelaxedTraceReplay ScalarAccessExactBoardClockedRelaxedSafety
  ScalarAccessExactBoardRegisterInput.

Open Scope Z_scope.

Section RegisterReplaySafety.
Context `{FloatOps}.
Context (invariant : SysState -> HartState -> Prop).
Context (safe : HartMacroObservation -> Prop).
Hypothesis relaxed_round_safe : forall sys h obs middle hm,
  invariant sys h ->
  scalar_exact_board_relaxed_trace_round sys h obs middle hm ->
  invariant middle hm /\ safe obs.

Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).
Local Notation handle := (sail_scalar_physical_effects board).

Theorem scalar_exact_board_register_replay_invariant_transfer admissible
    s mem inputs rounds sf mf sys h (safe_label : HartOutcome -> Prop) :
  (forall obs, safe obs -> safe_label (macro_boundary_outcome obs)) ->
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors admissible ->
  sail_macro_schedule handle
    (fun i r m => input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
      admissible (scalar_exact_board_register_input r (input_step_no i)) r m)
    s mem inputs rounds sf mf ->
  boundary (sys, h) s mem ->
  invariant sys h ->
  exists sysf hf observations labels,
    scalar_exact_board_relaxed_trace_schedule sys h observations sysf hf /\
    Forall (fun round => safe (fst round)) observations /\
    sail_schedule_outcomes handle s mem inputs rounds labels /\
    Forall safe_label labels /\
    boundary (sysf, hf) sf mf /\ invariant sysf hf.
Proof.
  intros Hlabel_safe Hmatch Hrun Hstart Hinv.
  destruct (scalar_exact_board_schedule_samples_register_inputs initial_ram disk sectors admissible
    s mem inputs rounds sf mf Hrun) as (canonical & Hsteps & Hclocked).
  destruct (scalar_exact_board_clocked_relaxed_invariant_transfer invariant safe relaxed_round_safe
    initial_ram disk sectors admissible s mem canonical rounds sf mf sys h safe_label
    Hlabel_safe Hmatch Hclocked Hstart Hinv)
    as (sysf & hf & observations & labels & Htrace & Hsafe & Hlabels & Hsafe_labels & Hfinal & Hinvf).
  pose proof (sail_schedule_outcomes_with_agreeing_run_inputs handle
    s mem canonical rounds labels inputs Hlabels Hsteps) as Hactual.
  exists sysf, hf, observations, labels.
  exact (conj Htrace (conj Hsafe (conj Hactual (conj Hsafe_labels (conj Hfinal Hinvf))))).
Qed.
End RegisterReplaySafety.
