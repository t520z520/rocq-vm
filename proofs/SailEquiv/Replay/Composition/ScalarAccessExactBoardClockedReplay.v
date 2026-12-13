(** * Recover clocked source steps and architectural labels from the same Sail run *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness BoardMmioTrace
  MacroScheduleTwoWayReplay DirectRelaxedBoard SailBoardInputs
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaSourceLabelledRelaxed
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardExactPmaClockedSourceSchedule.

Import ListNotations.
Open Scope Z_scope.

Section ClockedReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).
Local Notation handle := (sail_scalar_physical_effects board).

Theorem scalar_exact_board_clocked_replay_with_observations covered
    s mem inputs rounds sf mf :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors covered ->
  sail_macro_schedule handle
    (scalar_exact_board_clocked_replay_input initial_ram disk sectors covered)
    s mem inputs rounds sf mf ->
  forall sys h, boundary (sys, h) s mem ->
  exists sysf hf observations,
    let labels := map (fun round => macro_boundary_outcome (fst round)) observations in
    scalar_exact_board_source_labelled_schedule sys h observations sysf hf /\
    source_outcome_schedule scalar_exact_board_clocked_source_step (sys, h)
      inputs labels (sysf, hf) /\
    sail_schedule_outcomes handle s mem inputs rounds labels /\
    boundary (sysf, hf) sf mf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf.
Proof.
  intros Hmatch Hschedule.
  induction Hschedule as
    [s mem | s mem i waiting si mi trace inputs rounds sf mf Hadmit Hrun Htail IH];
    intros sys h Hstart.
  - exists sys, h, []. split; [constructor|]. split; [constructor|].
    split; [constructor|]. split; [exact Hstart|apply rt_refl].
  - destruct Hadmit as [Hcovered Hclock].
    pose proof (Hclock (sys, h) Hstart) as Hinput.
    destruct Hstart as [Hboundary Hmem].
    change (mem = memory sys) in Hmem. subst mem.
    destruct (Hmatch i sys h s waiting si mi trace Hboundary Hcovered Hrun)
      as (sysi & hi & obs & Hmemory & Hnext & Hstep & Hobs).
    destruct (IH sysi hi (conj Hnext Hmemory))
      as (sysf & hf & observations & Hsource & Hclocked & Hlabels & Hfinal & _).
    exists sysf, hf, ((obs, board_mmio_trace board (macro_bus_trace obs)) :: observations).
    assert (Hsource_full : scalar_exact_board_source_labelled_schedule sys h
      ((obs, board_mmio_trace board (macro_bus_trace obs)) :: observations) sysf hf).
    { econstructor; [exact Hstep|exact Hsource]. }
    split; [exact Hsource_full|].
    split.
    { econstructor; [|exact Hclocked]. split; [exact Hinput|].
      exists obs. exact (conj eq_refl Hstep). }
    split; [econstructor; eassumption|].
    split; [exact Hfinal|].
    now apply scalar_exact_board_source_labelled_schedule_in_relaxed_board in Hsource_full.
Qed.

End ClockedReplay.
