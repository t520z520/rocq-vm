(** * Synchronized register replay for fetch-only rounds with no MMIO *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM Interface.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome BoardMmioTrace ICacheBoundary
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaClockedSourceSchedule
  ScalarAccessBoardExactPmaObservedFetchOnlyMatchers
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardMachinePmmLegalize
  ScalarAccessExactBoardRegisterInput ScalarAccessExactBoardRelaxedTraceReplay
  ScalarAccessExactBoardRegisterReplaySynchronized.

Import ListNotations.
Open Scope Z_scope.

Section RegisterReplayFetchOnlyTrace.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).
Local Notation synchronized :=
  (scalar_exact_board_synchronized_register_schedule initial_ram disk sectors).

Theorem scalar_exact_board_synchronized_fetch_only_schedule
    admissible s mem inputs rounds sf mf :
  scalar_exact_board_fetch_only_outcome_matcher initial_ram disk sectors admissible ->
  sail_macro_schedule handle admissible s mem inputs rounds sf mf ->
  forall src, boundary src s mem ->
  exists dst observations,
    synchronized src s mem inputs rounds observations dst sf mf /\
    Forall (fun round => snd round = []) observations.
Proof.
  intro Hmatch.
  induction 1 as [s mem |
    s mem i waiting si mi trace inputs rounds sf mf Hadmit Hrun Hrest IH];
    intros [sys h] Hrelated.
  - exists (sys, h), []. split; [now constructor|constructor].
  - pose proof Hrelated as ([Hinvariant Hpmm] & Hmem).
    pose proof Hinvariant as (_ & _ & Hexact).
    pose proof (scalar_exact_board_input_agrees_with_registers 0x80000000 sys s
      (input_step_no i) (scalar_exact_boundary_devices _ _ _ _ Hexact)) as Hsample.
    change (mem = memory sys) in Hmem. subst mem.
    destruct (Hmatch i sys h s waiting si mi trace Hinvariant Hpmm Hadmit Hrun)
      as (sysi & hi & obs & Hnext_mem & Hround & Hempty).
    destruct Hround as [Hsource Hobs Hclock Hnext Hcontrols].
    assert (Hsource_round : scalar_exact_board_source_labelled_round sys h obs sysi hi).
    { split; [now left|]. destruct Hclock as [[Hsteps _ _] _]. exact Hsteps. }
    pose proof (scalar_board_machine_pmm_disabled_of_controls s si Hcontrols Hpmm) as Hpmm'.
    destruct (IH (sysi, hi) (conj (conj Hnext Hpmm') Hnext_mem))
      as (dst & observations & Htail & Hall).
    exists dst, ((obs, board_mmio_trace board (macro_bus_trace obs)) :: observations).
    split; [|constructor; assumption].
    eapply ScalarRegisterScheduleNext with (next := (sysi, hi)).
    + exact Hrelated.
    + exact Hrun.
    + split; [exact Hsample|]. exists obs. exact (conj eq_refl Hsource_round).
    + exact (scalar_exact_board_source_round_has_relaxed_trace _ _ _ _ _ Hsource_round).
    + exact Hobs.
    + exact Htail.
Qed.

Corollary scalar_exact_board_synchronized_fetch_only_schedule_from_reset
    admissible inputs rounds sf mf :
  let sys := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  scalar_exact_board_fetch_only_outcome_matcher initial_ram disk sectors admissible ->
  sail_macro_schedule handle admissible s (memory sys) inputs rounds sf mf ->
  exists dst observations,
    synchronized (sys, scalar_board_reset_hart) s (memory sys) inputs rounds observations dst sf mf /\
    Forall (fun round => snd round = []) observations.
Proof.
  intros sys s Hmatch Hschedule.
  assert (Hstart : boundary (sys, scalar_board_reset_hart) s (memory sys)).
  { split; [|reflexivity]. split.
    - split; [apply rt_refl|].
      split; [apply icache_byte_matches_ram_empty|].
      apply scalar_exact_board_boundary_from_reset. lia.
    - exact (scalar_exact_board_reset_machine_pmm_disabled 0x80000000). }
  exact (scalar_exact_board_synchronized_fetch_only_schedule admissible s (memory sys)
    inputs rounds sf mf Hmatch Hschedule (sys, scalar_board_reset_hart) Hstart).
Qed.
End RegisterReplayFetchOnlyTrace.
