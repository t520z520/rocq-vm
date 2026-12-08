(** * Give an exact source replay the same per-round inputs as Sail *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness BoundaryOutcomeAgreement
  SailBoardInputs MacroScheduleTwoWayReplay ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaSourceLabelledMatcherReplay.

Open Scope Z_scope.

Section ClockedSource.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Notation boundary := (scalar_exact_board_machine_pmm_boundary initial_ram disk sectors).
Local Notation handle := (sail_scalar_physical_effects board).

Definition scalar_exact_board_clocked_replay_boundary
    (state : SysState * HartState) s mem : Prop :=
  boundary (fst state) (snd state) s /\ mem = memory (fst state).

Definition scalar_exact_board_clocked_source_step i
    (state : SysState * HartState) label (next : SysState * HartState) : Prop :=
  i = sail_board_macro_input 0x80000000 (fst state) (input_step_no i) false /\
  exists observation,
    macro_boundary_outcome observation = label /\
    scalar_exact_board_source_labelled_round (fst state) (snd state) observation
      (fst next) (snd next).

Definition scalar_exact_board_clocked_replay_input
    (covered : macro_input -> ST.regstate -> SailPhysicalMemory -> Prop) i s mem : Prop :=
  covered i s mem /\
  forall state, scalar_exact_board_clocked_replay_boundary state s mem ->
    i = sail_board_macro_input 0x80000000 (fst state) (input_step_no i) false.

Lemma scalar_exact_board_clocked_source_round_matches covered :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors covered ->
  source_macro_sail_backward handle (scalar_exact_board_clocked_replay_input covered)
    scalar_exact_board_clocked_replay_boundary scalar_exact_board_clocked_source_step.
Proof.
  intros Hmatch [sys h] s mem i waiting sf mf trace label Hrelated [Hcovered Hclock] Hrun Hlabel.
  pose proof (Hclock (sys, h) Hrelated) as Hinput.
  destruct Hrelated as (Hboundary & Hmemory).
  change (mem = memory sys) in Hmemory. subst mem.
  destruct (Hmatch i sys h s waiting sf mf trace Hboundary Hcovered Hrun)
    as (sysf & hf & observation & Hmem & Hfinal & Hstep & Hobserved).
  exists (sysf, hf). split; [|exact (conj Hfinal Hmem)].
  split; [exact Hinput|]. exists observation. split; [|exact Hstep].
  eapply sail_macro_hart_outcome_unique; eassumption.
Qed.

Theorem scalar_exact_board_match_clocked_source_schedule covered s mem inputs rounds sf mf labels sys h :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors covered ->
  sail_macro_schedule handle (scalar_exact_board_clocked_replay_input covered)
    s mem inputs rounds sf mf ->
  sail_schedule_outcomes handle s mem inputs rounds labels ->
  scalar_exact_board_clocked_replay_boundary (sys, h) s mem ->
  exists sysf hf,
    source_outcome_schedule scalar_exact_board_clocked_source_step (sys, h) inputs labels (sysf, hf) /\
    scalar_exact_board_clocked_replay_boundary (sysf, hf) sf mf.
Proof.
  intros Hmatch Hschedule Hlabels Hboundary.
  destruct (lift_sail_outcome_schedule_to_source handle (scalar_exact_board_clocked_replay_input covered)
    scalar_exact_board_clocked_replay_boundary scalar_exact_board_clocked_source_step
    s mem inputs rounds sf mf labels (scalar_exact_board_clocked_source_round_matches covered Hmatch)
    Hschedule Hlabels (sys, h) Hboundary) as ([sysf hf] & Hsource & Hfinal).
  now exists sysf, hf.
Qed.
End ClockedSource.
