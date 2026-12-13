(** * Compose exact observed RAM rounds with retirement and trap labels *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus RamWriteAdapter MacroSchedule
  SeqMacroOutcome BoundaryOutcomeAgreement DirectRelaxedBoard ICacheBoundary
  ScalarAccessPointerMask ScalarAccessBoardControls ScalarAccessBoardMachinePmmLegalize
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardClockSchedule.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ExactOutcomes.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Record scalar_exact_board_ram_outcome_round i sys h s waiting sys1 h1 s1 trace observation : Prop := {
  ram_outcome_source : hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) bus h (sys_ram sys) observation h1 (sys_ram sys1);
  ram_outcome_observed : sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
    s (board_memory sys) waiting trace (macro_boundary_outcome observation);
  ram_outcome_clocked : scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys1 h1 s1;
  ram_outcome_boundary : boundary sys1 h1 s1;
  ram_outcome_controls : scalar_board_controls_preserved s s1
}.

Inductive scalar_exact_board_ram_outcome_schedule :
    SysState -> HartState -> ST.regstate ->
    list macro_input -> list (bool * ST.regstate * SailPhysicalMemory * list SailEvent) ->
    list HartMacroObservation -> SysState -> HartState -> Prop :=
| ScalarRamOutcomeScheduleDone sys h s :
    scalar_exact_board_ram_outcome_schedule sys h s [] [] [] sys h
| ScalarRamOutcomeScheduleNext sys h s i waiting sys1 h1 s1 trace observation
      inputs boundaries observations sysf hf :
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s (board_memory sys) waiting s1 (board_memory sys1) trace ->
    scalar_exact_board_ram_outcome_round i sys h s waiting sys1 h1 s1 trace observation ->
    scalar_exact_board_ram_outcome_schedule sys1 h1 s1 inputs boundaries observations sysf hf ->
    scalar_exact_board_ram_outcome_schedule sys h s (i :: inputs)
      ((waiting, s1, board_memory sys1, trace) :: boundaries)
      (observation :: observations) sysf hf.

Definition scalar_exact_board_ram_outcome_matcher
    (admissible : macro_input -> ST.regstate -> SailPhysicalMemory -> Prop) : Prop :=
  forall i sys h s waiting s1 mem1 trace,
    boundary sys h s ->
    scalar_pmm_disabled s PrivM ->
    admissible i s (board_memory sys) ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s (board_memory sys) waiting s1 mem1 trace ->
    exists sys1 h1 observation,
      mem1 = board_memory sys1 /\
      scalar_exact_board_ram_outcome_round i sys h s waiting sys1 h1 s1 trace observation.

Theorem scalar_exact_board_replay_ram_outcome_schedule admissible
    s mem inputs boundaries sf memf :
  scalar_exact_board_ram_outcome_matcher admissible ->
  sail_macro_schedule handle admissible s mem inputs boundaries sf memf ->
  forall sys h,
    mem = board_memory sys -> boundary sys h s -> scalar_pmm_disabled s PrivM ->
    exists sysf hf observations,
      scalar_exact_board_ram_outcome_schedule sys h s inputs boundaries observations sysf hf /\
      boundary sysf hf sf /\ scalar_pmm_disabled sf PrivM /\ memf = board_memory sysf.
Proof.
  intro Hmatch.
  induction 1 as [s mem | s mem i waiting s1 mem1 trace inputs boundaries sf memf
    Hadmit Hrun Htail IH]; intros sys h Hmem Hinvariant Hpmm.
  - exists sys, h, []. split; [constructor|exact (conj Hinvariant (conj Hpmm Hmem))].
  - subst mem.
    destruct (Hmatch i sys h s waiting s1 mem1 trace Hinvariant Hpmm Hadmit Hrun)
      as (sys1 & h1 & observation & Hmem1 & Hround).
    pose proof (ram_outcome_boundary _ _ _ _ _ _ _ _ _ _ Hround) as Hnext.
    pose proof (ram_outcome_controls _ _ _ _ _ _ _ _ _ _ Hround) as Hcontrols.
    pose proof (scalar_board_machine_pmm_disabled_of_controls s s1 Hcontrols Hpmm) as Hpmm1.
    destruct (IH sys1 h1 Hmem1 Hnext Hpmm1) as (sysf & hf & observations & Htail' & Hfinal).
    exists sysf, hf, (observation :: observations).
    split; [|exact Hfinal].
    rewrite Hmem1 in Hrun |- *.
    exact (ScalarRamOutcomeScheduleNext sys h s i waiting sys1 h1 s1 trace observation
      inputs boundaries observations sysf hf Hrun Hround Htail').
Qed.

Theorem scalar_exact_board_replay_ram_outcome_schedule_from_reset admissible
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  scalar_exact_board_ram_outcome_matcher admissible ->
  sail_macro_schedule handle admissible s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_ram_outcome_schedule sys0 h0 s0 inputs boundaries observations sysf hf /\
    boundary sysf hf sf /\ scalar_pmm_disabled sf PrivM /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hmatch Hschedule.
  apply (scalar_exact_board_replay_ram_outcome_schedule admissible
    s0 (board_memory sys0) inputs boundaries sf memf Hmatch Hschedule sys0 h0 eq_refl).
  - split; [apply rt_refl|].
    split; [apply icache_byte_matches_ram_empty|].
    apply scalar_exact_board_boundary_from_reset. lia.
  - exact (scalar_exact_board_reset_machine_pmm_disabled 0x80000000).
Qed.
Theorem scalar_exact_board_ram_outcome_schedule_is_relaxed sys h s
    inputs boundaries observations sysf hf :
  scalar_exact_board_ram_outcome_schedule sys h s inputs boundaries observations sysf hf ->
  clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf.
Proof.
  induction 1 as [sys h s | sys h s i waiting sys1 h1 s1 trace observation
    inputs boundaries observations sysf hf _ Hround _ IH].
  - apply rt_refl.
  - destruct Hround as [_ _ [[Hsilent _ _] _] _ _].
    eapply rt_trans; [|exact IH].
    apply sail_board_silent_schedule_in_relaxed_board; [reflexivity|exact Hsilent].
Qed.
End ExactOutcomes.
