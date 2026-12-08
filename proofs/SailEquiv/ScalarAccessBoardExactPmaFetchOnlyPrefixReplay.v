(** * Ordered mixed replay with an empty MMIO projection throughout a fetch-only prefix *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM Interface.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus MacroSchedule
  SeqMacroOutcome BoardMmioTrace ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaMmioTraceReplay ScalarAccessBoardExactPmaObservedFetchOnlyMatchers
  ScalarAccessExactBoardPmpTorMixedMatcher.

Import ListNotations.

Section FetchOnlyPrefixReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Notation board := ScalarAccessBoardExactPmaMmioTraceReplay.board.
Local Notation handle := ScalarAccessBoardExactPmaMmioTraceReplay.handle.
Local Notation board_memory := ScalarAccessBoardExactPmaMmioTraceReplay.board_memory.
Local Notation boundary := (scalar_exact_board_machine_pmm_boundary initial_ram disk sectors).
Local Notation replay := (scalar_exact_board_mmio_trace_schedule initial_ram disk sectors).

Theorem scalar_exact_board_replay_fetch_only_prefix_with_mixed_suffix
    fetch_only suffix s mem prefix prefix_boundaries middle middle_mem :
  scalar_exact_board_fetch_only_outcome_matcher initial_ram disk sectors fetch_only ->
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors suffix ->
  sail_macro_schedule handle fetch_only s mem prefix prefix_boundaries middle middle_mem ->
  forall tail tail_boundaries sf memf,
    sail_macro_schedule handle suffix middle middle_mem tail tail_boundaries sf memf ->
    forall sys h,
      mem = board_memory sys -> boundary sys h s ->
      exists sysf hf prefix_observations tail_observations,
        replay sys h s (prefix ++ tail) (prefix_boundaries ++ tail_boundaries)
          (prefix_observations ++ tail_observations) sysf hf /\
        length prefix_observations = length prefix /\
        Forall (fun rnd => snd rnd = []) prefix_observations /\
        boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros Hfetch Hsuffix Hprefix.
  induction Hprefix as [s mem | s mem i waiting si mi trace xs bs last mf Hadmit Hrun Hrest IH];
    intros tail tail_boundaries sf memf Htail sys h Hmem Hboundary; subst mem.
  - destruct (scalar_exact_board_replay_mmio_trace_schedule_with_matcher initial_ram disk sectors
      suffix s (board_memory sys) tail tail_boundaries sf memf Hsuffix Htail sys h eq_refl Hboundary)
      as (sysf & hf & observations & Hsteps & Hfinal).
    exists sysf, hf, [], observations.
    split; [exact Hsteps|]. split; [reflexivity|].
    split; [constructor|exact Hfinal].
  - destruct (scalar_exact_board_fetch_only_round_in_mixed_replay initial_ram disk sectors
      fetch_only Hfetch i sys h s waiting si mi trace Hboundary Hadmit Hrun)
      as (sys1 & h1 & observation & Hmemory & Hnext & Hround & Hempty).
    destruct (IH tail tail_boundaries sf memf Htail sys1 h1 Hmemory Hnext)
      as (sysf & hf & pre & post & Hsteps & Hlength & Hall & Hfinal).
    exists sysf, hf, ((observation, board_mmio_trace board (macro_bus_trace observation)) :: pre), post.
    split.
    { rewrite Hmemory in Hrun |- *. cbn [app].
      econstructor; [exact Hrun|exact Hround|exact Hsteps]. }
    split; [now cbn; rewrite Hlength|].
    split; [constructor; assumption|exact Hfinal].
Qed.
End FetchOnlyPrefixReplay.
