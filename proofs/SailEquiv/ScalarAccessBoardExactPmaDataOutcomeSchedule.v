(** * Interleave exact RAM and routed timer labels across generated boundaries *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome RamWriteAdapter MacroSchedule ScheduledOutcomeUniqueness
  ICacheBoundary DirectRelaxedBoard ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary ScalarAccessBoardClockSchedule
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardMachinePmmLegalize
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaTimerOutcome.

Import ListNotations.
Open Scope Z_scope.

Section ExactDataOutcomes.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Inductive scalar_exact_board_data_outcome_round i sys h s waiting sys1 h1 s1 trace :
    HartMacroObservation -> option BusTxn -> Prop :=
| ScalarDataOutcomeRam observation :
    scalar_exact_board_ram_outcome_round initial_ram disk sectors
      i sys h s waiting sys1 h1 s1 trace observation ->
    scalar_exact_board_data_outcome_round i sys h s waiting sys1 h1 s1 trace observation None
| ScalarDataOutcomeTimer sys_data observation txn :
    scalar_exact_board_timer_outcome_round initial_ram disk sectors
      i sys h s waiting sys_data sys1 h1 s1 trace observation txn ->
    scalar_exact_board_data_outcome_round i sys h s waiting sys1 h1 s1 trace observation (Some txn).

Inductive scalar_exact_board_data_outcome_schedule :
    SysState -> HartState -> ST.regstate ->
    list macro_input -> list (bool * ST.regstate * SailPhysicalMemory * list SailEvent) ->
    list (HartMacroObservation * option BusTxn) -> SysState -> HartState -> Prop :=
| ScalarDataOutcomesDone sys h s :
    scalar_exact_board_data_outcome_schedule sys h s [] [] [] sys h
| ScalarDataOutcomesNext sys h s i waiting sys1 h1 s1 trace observation device
      inputs boundaries observations sysf hf :
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s (board_memory sys) waiting s1 (board_memory sys1) trace ->
    scalar_exact_board_data_outcome_round i sys h s waiting sys1 h1 s1 trace observation device ->
    scalar_exact_board_data_outcome_schedule sys1 h1 s1 inputs boundaries observations sysf hf ->
    scalar_exact_board_data_outcome_schedule sys h s (i :: inputs)
      ((waiting, s1, board_memory sys1, trace) :: boundaries)
      ((observation, device) :: observations) sysf hf.

Definition scalar_exact_board_data_outcome_input ram_input i s mem : Prop :=
  ram_input i s mem \/ scalar_exact_board_observed_timer_outcome_input initial_ram disk sectors i s mem.

Theorem scalar_exact_board_data_outcome_schedule_projects_outcomes sys h s
    inputs boundaries observations sysf hf :
  scalar_exact_board_data_outcome_schedule sys h s inputs boundaries observations sysf hf ->
  sail_schedule_outcomes handle s (board_memory sys) inputs boundaries
    (map (fun round => macro_boundary_outcome (fst round)) observations).
Proof.
  induction 1 as [sys h s | sys h s i waiting sys1 h1 s1 trace observation device
    inputs boundaries observations sysf hf Hrun Hround _ IH].
  - constructor.
  - econstructor; [exact Hrun| |exact IH].
    destruct Hround as [obs [_ Hobserved _ _ _] | data obs txn [_ _ _ _ Hobserved _ _]];
      exact Hobserved.
Qed.

Theorem scalar_exact_board_data_outcome_schedule_is_relaxed sys h s
    inputs boundaries observations sysf hf :
  scalar_exact_board_data_outcome_schedule sys h s inputs boundaries observations sysf hf ->
  clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf.
Proof.
  induction 1 as [sys h s | sys h s i waiting sys1 h1 s1 trace observation device
    inputs boundaries observations sysf hf _ Hround _ IH].
  - apply rt_refl.
  - eapply rt_trans; [|exact IH].
    apply sail_board_silent_schedule_in_relaxed_board; [reflexivity|].
    destruct Hround as [obs [_ _ [[Hsilent _ _] _] _ _] |
      data obs txn [_ _ _ _ _ [[Hsilent _ _] _] _]]; exact Hsilent.
Qed.

Theorem scalar_exact_board_replay_data_outcome_schedule_with_timer ram_input timer_input
    s mem inputs boundaries sf memf :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors ram_input ->
  scalar_exact_board_timer_outcome_matcher initial_ram disk sectors timer_input ->
  sail_macro_schedule handle (fun i s mem => ram_input i s mem \/ timer_input i s mem)
    s mem inputs boundaries sf memf ->
  forall sys h,
    mem = board_memory sys -> boundary sys h s ->
    exists sysf hf observations,
      scalar_exact_board_data_outcome_schedule sys h s inputs boundaries observations sysf hf /\
      boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros Hram_matcher Htimer_matcher.
  induction 1 as [s mem | s mem i waiting s1 mem1 trace inputs boundaries sf memf
    Hadmit Hrun Htail IH]; intros sys h Hmem Hboundary.
  - subst mem. exists sys, h, []. split; [constructor|now split].
  - subst mem. destruct Hadmit as [Hram | Htimer].
    + destruct Hboundary as (Hinvariant & Hpmm).
      destruct (Hram_matcher i sys h s waiting s1 mem1 trace Hinvariant Hpmm Hram Hrun)
        as (sys1 & h1 & observation & Hmemory & Hround).
      assert (Hnext : boundary sys1 h1 s1).
      { destruct Hround as [_ _ _ Hnext Hcontrols].
        exact (conj Hnext (scalar_board_machine_pmm_disabled_of_controls s s1 Hcontrols Hpmm)). }
      destruct (IH sys1 h1 Hmemory Hnext) as (sysf & hf & observations & Htail' & Hfinal).
      exists sysf, hf, ((observation, None) :: observations).
      split; [|exact Hfinal]. rewrite Hmemory in Hrun |- *.
      econstructor; [exact Hrun|eapply ScalarDataOutcomeRam; exact Hround|exact Htail'].
    + destruct (Htimer_matcher i sys h s waiting s1 mem1 trace Hboundary Htimer Hrun)
        as (sys_data & sys1 & h1 & observation & txn & Hmemory & Hround).
      assert (Hnext : boundary sys1 h1 s1) by (destruct Hround; assumption).
      destruct (IH sys1 h1 Hmemory Hnext) as (sysf & hf & observations & Htail' & Hfinal).
      exists sysf, hf, ((observation, Some txn) :: observations).
      split; [|exact Hfinal]. rewrite Hmemory in Hrun |- *.
      econstructor; [exact Hrun|eapply ScalarDataOutcomeTimer; exact Hround|exact Htail'].
Qed.

Theorem scalar_exact_board_replay_data_outcome_schedule ram_input
    s mem inputs boundaries sf memf :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors ram_input ->
  sail_macro_schedule handle (scalar_exact_board_data_outcome_input ram_input)
    s mem inputs boundaries sf memf ->
  forall sys h,
    mem = board_memory sys -> boundary sys h s ->
    exists sysf hf observations,
      scalar_exact_board_data_outcome_schedule sys h s inputs boundaries observations sysf hf /\
      boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intro Hram_matcher.
  exact (scalar_exact_board_replay_data_outcome_schedule_with_timer ram_input
    (scalar_exact_board_observed_timer_outcome_input initial_ram disk sectors)
    s mem inputs boundaries sf memf Hram_matcher
    (scalar_exact_board_observed_timer_outcome_matcher initial_ram disk sectors)).
Qed.

Theorem scalar_exact_board_replay_data_outcome_schedule_from_reset_with_timer ram_input timer_input
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors ram_input ->
  scalar_exact_board_timer_outcome_matcher initial_ram disk sectors timer_input ->
  sail_macro_schedule handle (fun i s mem => ram_input i s mem \/ timer_input i s mem)
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_data_outcome_schedule sys0 h0 s0 inputs boundaries observations sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hmatch Htimer Hschedule.
  assert (Hinitial : boundary sys0 h0 s0).
  { split.
    - split; [apply rt_refl|]. split; [apply icache_byte_matches_ram_empty|].
      apply scalar_exact_board_boundary_from_reset. lia.
    - exact (scalar_exact_board_reset_machine_pmm_disabled 0x80000000). }
  destruct (scalar_exact_board_replay_data_outcome_schedule_with_timer ram_input timer_input s0
    (board_memory sys0) inputs boundaries sf memf Hmatch Htimer Hschedule sys0 h0 eq_refl Hinitial)
    as (sysf & hf & observations & Hsteps & Hfinal).
  exists sysf, hf, observations. split; [exact Hsteps|]. split; [|exact Hfinal].
  exact (scalar_exact_board_data_outcome_schedule_is_relaxed sys0 h0 s0
    inputs boundaries observations sysf hf Hsteps).
Qed.

Theorem scalar_exact_board_replay_data_outcome_schedule_from_reset ram_input
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors ram_input ->
  sail_macro_schedule handle (scalar_exact_board_data_outcome_input ram_input)
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_data_outcome_schedule sys0 h0 s0 inputs boundaries observations sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hram_matcher.
  exact (scalar_exact_board_replay_data_outcome_schedule_from_reset_with_timer ram_input
    (scalar_exact_board_observed_timer_outcome_input initial_ram disk sectors)
    inputs boundaries sf memf Hram_matcher
    (scalar_exact_board_observed_timer_outcome_matcher initial_ram disk sectors)).
Qed.

End ExactDataOutcomes.
