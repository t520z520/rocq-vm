(** * Interleave exact RAM and routed timer labels across generated boundaries *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement RamReadAdapter RamWriteAdapter MacroSchedule ScheduledOutcomeUniqueness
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
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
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
    scalar_exact_board_data_outcome_round i sys h s waiting sys1 h1 s1 trace observation (Some txn)
| ScalarDataOutcomeNoDevice observation :
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys) observation h1 (sys_ram sys1) ->
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome observation) ->
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys1 h1 s1 ->
    scalar_exact_board_data_outcome_round i sys h s waiting sys1 h1 s1 trace observation None.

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
    destruct Hround as [obs [_ Hobserved _ _ _] | data obs txn [_ _ _ _ Hobserved _ _] | obs _ Hobserved _];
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
      data obs txn [_ _ _ _ _ [[Hsilent _ _] _] _] |
      obs _ _ [[Hsilent _ _] _]]; exact Hsilent.
Qed.

Definition scalar_exact_board_data_outcome_matcher
    (admissible : macro_input -> ST.regstate -> SailPhysicalMemory -> Prop) : Prop :=
  forall i sys h s waiting s1 mem1 trace,
    boundary sys h s ->
    admissible i s (board_memory sys) ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s (board_memory sys) waiting s1 mem1 trace ->
    exists sys1 h1 observation device,
      mem1 = board_memory sys1 /\ boundary sys1 h1 s1 /\
      scalar_exact_board_data_outcome_round i sys h s waiting sys1 h1 s1 trace observation device.

Theorem scalar_exact_board_replay_data_outcome_schedule_with_matcher admissible
    s mem inputs boundaries sf memf :
  scalar_exact_board_data_outcome_matcher admissible ->
  sail_macro_schedule handle admissible s mem inputs boundaries sf memf ->
  forall sys h,
    mem = board_memory sys -> boundary sys h s ->
    exists sysf hf observations,
      scalar_exact_board_data_outcome_schedule sys h s inputs boundaries observations sysf hf /\
      boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intro Hmatch.
  induction 1 as [s mem | s mem i waiting s1 mem1 trace inputs boundaries sf memf
    Hadmit Hrun Htail IH]; intros sys h Hmem Hboundary; subst mem.
  - exists sys, h, []. split; [constructor|now split].
  - destruct (Hmatch i sys h s waiting s1 mem1 trace Hboundary Hadmit Hrun)
      as (sys1 & h1 & observation & device & Hmemory & Hnext & Hround).
    destruct (IH sys1 h1 Hmemory Hnext) as (sysf & hf & observations & Htail' & Hfinal).
    exists sysf, hf, ((observation, device) :: observations).
    split; [|exact Hfinal]. rewrite Hmemory in Hrun |- *.
    econstructor; eassumption.
Qed.

Theorem scalar_exact_board_ram_timer_data_outcome_matcher ram_input timer_input :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors ram_input ->
  scalar_exact_board_timer_outcome_matcher initial_ram disk sectors timer_input ->
  scalar_exact_board_data_outcome_matcher
    (fun i s mem => ram_input i s mem \/ timer_input i s mem).
Proof.
  intros Hram_matcher Htimer_matcher i sys h s waiting s1 mem1 trace Hboundary
    [Hram | Htimer] Hrun.
  - destruct Hboundary as (Hinvariant & Hpmm).
    destruct (Hram_matcher i sys h s waiting s1 mem1 trace Hinvariant Hpmm Hram Hrun)
      as (sys1 & h1 & observation & Hmemory & Hround).
    exists sys1, h1, observation, None. split; [exact Hmemory|].
    split; [|now constructor].
    destruct Hround as [_ _ _ Hnext Hcontrols].
    exact (conj Hnext (scalar_board_machine_pmm_disabled_of_controls s s1 Hcontrols Hpmm)).
  - destruct (Htimer_matcher i sys h s waiting s1 mem1 trace Hboundary Htimer Hrun)
      as (sys_data & sys1 & h1 & observation & txn & Hmemory & Hround).
    exists sys1, h1, observation, (Some txn). split; [exact Hmemory|].
    split; [now destruct Hround|].
    eapply ScalarDataOutcomeTimer; exact Hround.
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
  intros Hram Htimer.
  apply scalar_exact_board_replay_data_outcome_schedule_with_matcher.
  now apply scalar_exact_board_ram_timer_data_outcome_matcher.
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

Theorem scalar_exact_board_replay_data_outcome_schedule_from_reset_with_matcher admissible
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  scalar_exact_board_data_outcome_matcher admissible ->
  sail_macro_schedule handle admissible
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_data_outcome_schedule sys0 h0 s0 inputs boundaries observations sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hmatch Hschedule.
  assert (Hinitial : boundary sys0 h0 s0).
  { split.
    - split; [apply rt_refl|]. split; [apply icache_byte_matches_ram_empty|].
      apply scalar_exact_board_boundary_from_reset. lia.
    - exact (scalar_exact_board_reset_machine_pmm_disabled 0x80000000). }
  destruct (scalar_exact_board_replay_data_outcome_schedule_with_matcher admissible s0
    (board_memory sys0) inputs boundaries sf memf Hmatch Hschedule sys0 h0 eq_refl Hinitial)
    as (sysf & hf & observations & Hsteps & Hfinal).
  exists sysf, hf, observations. split; [exact Hsteps|]. split; [|exact Hfinal].
  exact (scalar_exact_board_data_outcome_schedule_is_relaxed sys0 h0 s0
    inputs boundaries observations sysf hf Hsteps).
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
  intros sys0 h0 s0 Hram Htimer.
  apply scalar_exact_board_replay_data_outcome_schedule_from_reset_with_matcher.
  now apply scalar_exact_board_ram_timer_data_outcome_matcher.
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
