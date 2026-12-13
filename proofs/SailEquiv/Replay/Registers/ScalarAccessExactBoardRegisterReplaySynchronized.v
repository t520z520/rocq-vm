(** * Relate every source boundary to its observed Sail boundary *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailRun RamWriteAdapter
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule SeqMacroOutcome BoundaryOutcomeAgreement
  ScheduledOutcomeUniqueness MacroScheduleTwoWayReplay BoardMmioTrace
  ScalarAccessBoardExactPmaClockedSourceSchedule
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessExactBoardRegisterInput ScalarAccessExactBoardRelaxedTraceReplay.

Import ListNotations.
Open Scope Z_scope.

Section SynchronizedRegisterReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).
Local Notation observed := (HartMacroObservation * list BusTxn)%type.
Local Notation generated_round := (bool * ST.regstate * SailPhysicalMemory * list SailEvent)%type.

Inductive scalar_exact_board_synchronized_register_schedule :
  SysState * HartState -> ST.regstate -> SailPhysicalMemory ->
  list macro_input -> list generated_round -> list observed ->
  SysState * HartState -> ST.regstate -> SailPhysicalMemory -> Prop :=
| ScalarRegisterScheduleDone src s mem :
    boundary src s mem ->
    scalar_exact_board_synchronized_register_schedule src s mem [] [] [] src s mem
| ScalarRegisterScheduleNext src s mem i waiting si mi trace obs next
    inputs rounds observations dst sf mf :
    boundary src s mem ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting si mi trace ->
    scalar_exact_board_clocked_source_step
      (scalar_exact_board_register_input s (input_step_no i)) src
      (macro_boundary_outcome obs) next ->
    scalar_exact_board_relaxed_trace_round (fst src) (snd src) obs (fst next) (snd next) ->
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s mem waiting trace (macro_boundary_outcome obs) ->
    scalar_exact_board_synchronized_register_schedule
      next si mi inputs rounds observations dst sf mf ->
    scalar_exact_board_synchronized_register_schedule
      src s mem (i :: inputs) ((waiting, si, mi, trace) :: rounds)
      ((obs, board_mmio_trace board (macro_bus_trace obs)) :: observations) dst sf mf.

Theorem scalar_exact_board_match_synchronized_register_schedule admissible
    s mem inputs rounds sf mf :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors admissible ->
  sail_macro_schedule handle
    (fun i r m => input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
      admissible (scalar_exact_board_register_input r (input_step_no i)) r m)
    s mem inputs rounds sf mf ->
  forall src, boundary src s mem ->
  exists dst observations,
    scalar_exact_board_synchronized_register_schedule
      src s mem inputs rounds observations dst sf mf.
Proof.
  intro Hmatch.
  induction 1 as [s mem |
    s mem i waiting si mi trace inputs rounds sf mf [Hexit [Htick Hadmit]] Hrun Hrest IH];
    intros [sys h] Hrelated.
  - exists (sys, h), []. now constructor.
  - pose proof (scalar_exact_board_clocked_case_from_registers initial_ram disk sectors
      admissible (scalar_exact_board_register_input s (input_step_no i)) s mem
      Hadmit eq_refl) as [_ Hinput].
    pose proof (Hinput (sys, h) Hrelated) as Hclock.
    destruct Hrelated as (Hboundary & Hmemory).
    change (mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) in Hmemory.
    subst mem.
    assert (Hcanonical_run :
      sail_macro_step handle (input_step_no i) false (fun _ => true)
        s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) waiting si mi trace).
    { now rewrite <- Hexit, <- Htick. }
    destruct (Hmatch (scalar_exact_board_register_input s (input_step_no i))
      sys h s waiting si mi trace Hboundary Hadmit Hcanonical_run)
      as (sysi & hi & obs & Hnext_mem & Hnext_boundary & Hsource & Hobs).
    destruct (IH (sysi, hi) (conj Hnext_boundary Hnext_mem)) as (dst & observations & Htail).
    exists dst, ((obs, board_mmio_trace board (macro_bus_trace obs)) :: observations).
    eapply ScalarRegisterScheduleNext with (next := (sysi, hi)).
    + exact (conj Hboundary eq_refl).
    + exact Hrun.
    + split; [exact Hclock|].
      exists obs. exact (conj eq_refl Hsource).
    + exact (scalar_exact_board_source_round_has_relaxed_trace _ _ _ _ _ Hsource).
    + rewrite Hexit. exact Hobs.
    + exact Htail.
Qed.

Theorem scalar_exact_board_synchronized_register_schedule_projects
    src s mem inputs rounds observations dst sf mf :
  scalar_exact_board_synchronized_register_schedule
    src s mem inputs rounds observations dst sf mf ->
  let labels := map (fun round => macro_boundary_outcome (fst round)) observations in
  source_outcome_schedule scalar_exact_board_clocked_source_step src
    (scalar_exact_board_sample_schedule s inputs rounds) labels dst /\
  sail_schedule_outcomes handle s mem inputs rounds labels /\
  scalar_exact_board_relaxed_trace_schedule (fst src) (snd src) observations (fst dst) (snd dst) /\
  boundary dst sf mf.
Proof.
  induction 1 as [src s mem Hrelated |
    src s mem i waiting si mi trace obs next inputs rounds observations dst sf mf
    Hrelated Hrun Hsource Hrelaxed Hlabel Hrest IH].
  - split; [constructor|]. split; [constructor|].
    split; [constructor|exact Hrelated].
  - cbn.
    destruct IH as (Hsource_tail & Hlabels_tail & Hrelaxed_tail & Hfinal).
    split; [econstructor; eassumption|].
    split; [econstructor; eassumption|].
    split; [econstructor; eassumption|exact Hfinal].
Qed.
End SynchronizedRegisterReplay.
