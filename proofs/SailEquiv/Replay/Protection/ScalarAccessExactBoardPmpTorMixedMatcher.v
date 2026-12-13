(** * Add fetch-only TOR phases to a certified mixed board matcher *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM Interface.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro MacroSchedule
  SailPhysicalBus SeqMacroOutcome BoardMmioTrace
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardMachinePmmLegalize
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaDataOutcomeSchedule
  ScalarAccessBoardExactPmaMmioTraceReplay ScalarAccessBoardExactPmaCertifiedMatcherReplay
  ScalarAccessBoardExactPmaObservedFetchOnlyMatchers ScalarAccessExactBoardPmpTorFetchOnlyPhases.

Import ListNotations.
Open Scope Z_scope.

Section FetchOnlyMixed.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Notation board := ScalarAccessBoardExactPmaMmioTraceReplay.board.
Local Notation handle := ScalarAccessBoardExactPmaMmioTraceReplay.handle.
Local Notation board_memory := ScalarAccessBoardExactPmaMmioTraceReplay.board_memory.
Local Notation boundary := (scalar_exact_board_machine_pmm_boundary initial_ram disk sectors).

Lemma scalar_exact_board_fetch_only_round_in_mixed_replay admissible :
  scalar_exact_board_fetch_only_outcome_matcher initial_ram disk sectors admissible ->
  forall i sys h s waiting s1 mem1 trace,
    boundary sys h s ->
    admissible i s (board_memory sys) ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s (board_memory sys) waiting s1 mem1 trace ->
    exists sys1 h1 observation,
      mem1 = board_memory sys1 /\ boundary sys1 h1 s1 /\
      scalar_exact_board_mmio_trace_round initial_ram disk sectors
        i sys h s waiting sys1 h1 s1 trace observation /\
      board_mmio_trace board (macro_bus_trace observation) = [].
Proof.
  intros Hmatch i sys h s waiting s1 mem1 trace [Hinitial Hpmm] Hadmit Hrun.
  destruct (Hmatch i sys h s waiting s1 mem1 trace Hinitial Hpmm Hadmit Hrun)
    as (sys1 & h1 & observation & Hmem & Hround & Hempty).
  exists sys1, h1, observation.
  split; [exact Hmem|]. split.
  - split.
    + eapply ram_outcome_boundary. exact Hround.
    + apply (scalar_board_machine_pmm_disabled_of_controls s s1).
      * eapply ram_outcome_controls. exact Hround.
      * exact Hpmm.
  - split; [|exact Hempty].
    apply ScalarMmioTraceFromDataRound with (device := None).
    apply ScalarDataOutcomeRam. exact Hround.
Qed.

Lemma scalar_exact_board_mmio_trace_matcher_from_fetch_only admissible :
  scalar_exact_board_fetch_only_outcome_matcher initial_ram disk sectors admissible ->
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors admissible.
Proof.
  intros Hmatch i sys h s waiting s1 mem1 trace Hinitial Hadmit Hrun.
  destruct (scalar_exact_board_fetch_only_round_in_mixed_replay admissible Hmatch
    i sys h s waiting s1 mem1 trace Hinitial Hadmit Hrun)
    as (sys1 & h1 & observation & Hmem & Hnext & Hround & _).
  exists sys1, h1, observation. exact (conj Hmem (conj Hnext Hround)).
Qed.

Theorem scalar_exact_board_tor_or_mmio_matcher admissible :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors admissible ->
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (fun i s mem => scalar_exact_board_tor_fetch_only_input i s mem \/ admissible i s mem).
Proof.
  intro Hmixed.
  apply scalar_exact_board_mmio_trace_matcher_union; [|exact Hmixed].
  apply scalar_exact_board_mmio_trace_matcher_from_fetch_only.
  apply scalar_exact_board_tor_fetch_only_matcher.
Qed.
End FetchOnlyMixed.
