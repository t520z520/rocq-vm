(** * Source-labelled replay with an empty MMIO projection for every round *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM Interface.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro MacroSchedule
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome ScheduledOutcomeUniqueness BoardMmioTrace
  ICacheBoundary ScalarAccessPointerMask ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaObservedFetchOnlyMatchers
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardMachinePmmLegalize.

Import ListNotations.
Open Scope Z_scope.

Section FetchOnlyReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Theorem scalar_exact_board_replay_fetch_only_schedule admissible s mem inputs boundaries sf memf :
  scalar_exact_board_fetch_only_outcome_matcher initial_ram disk sectors admissible ->
  sail_macro_schedule handle admissible s mem inputs boundaries sf memf ->
  forall sys h,
    mem = board_memory sys -> boundary sys h s -> scalar_pmm_disabled s PrivM ->
    exists sysf hf observations,
      scalar_exact_board_source_labelled_schedule sys h observations sysf hf /\
      sail_schedule_outcomes handle s mem inputs boundaries
        (map (fun round => macro_boundary_outcome (fst round)) observations) /\
      Forall (fun round => snd round = []) observations /\
      boundary sysf hf sf /\ scalar_pmm_disabled sf PrivM /\ memf = board_memory sysf.
Proof.
  intro Hmatch.
  induction 1 as [s mem | s mem i waiting si mi trace xs bs final final_mem Hadmit Hrun Hrest IH];
    intros sys h Hmem Hinvariant Hpmm; subst mem.
  - exists sys, h, []. split; [constructor|]. split; [constructor|].
    split; [constructor|exact (conj Hinvariant (conj Hpmm eq_refl))].
  - destruct (Hmatch i sys h s waiting si mi trace Hinvariant Hpmm Hadmit Hrun)
      as (sys1 & h1 & observation & Hmemory & Hround & Hempty).
    destruct Hround as [Hsource Hobs Hclock Hnext Hcontrols].
    pose proof (scalar_board_machine_pmm_disabled_of_controls s si Hcontrols Hpmm) as Hpmm1.
    destruct (IH sys1 h1 Hmemory Hnext Hpmm1)
      as (sysf & hf & observations & Htail & Houtcomes & Hall & Hfinal).
    exists sysf, hf, ((observation, board_mmio_trace board (macro_bus_trace observation)) :: observations).
    split.
    { econstructor; [|exact Htail].
      split; [now left|].
      destruct Hclock as [[Hsteps _ _] _]. exact Hsteps. }
    split.
    { exact (@SailOutcomesNext SailPhysicalMemory handle s (board_memory sys) i waiting si mi trace xs bs
        (macro_boundary_outcome observation) _ Hrun Hobs Houtcomes). }
    split; [constructor; assumption|exact Hfinal].
Qed.

Theorem scalar_exact_board_replay_fetch_only_schedule_from_reset admissible inputs boundaries sf memf :
  let sys := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  scalar_exact_board_fetch_only_outcome_matcher initial_ram disk sectors admissible ->
  sail_macro_schedule handle admissible s (board_memory sys) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_source_labelled_schedule sys h observations sysf hf /\
    sail_schedule_outcomes handle s (board_memory sys) inputs boundaries
      (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    Forall (fun round => snd round = []) observations /\
    memf = board_memory sysf.
Proof.
  intros sys h s Hmatch Hschedule.
  assert (Hinitial : boundary sys h s).
  { split; [apply rt_refl|].
    split; [apply icache_byte_matches_ram_empty|].
    apply scalar_exact_board_boundary_from_reset.
    lia. }
  destruct (scalar_exact_board_replay_fetch_only_schedule admissible _ _ _ _ _ _
    Hmatch Hschedule sys h eq_refl Hinitial
    (scalar_exact_board_reset_machine_pmm_disabled 0x80000000))
    as (sysf & hf & observations & Hsource & Hlabels & Hempty & _ & _ & Hmem).
  exists sysf, hf, observations.
  exact (conj Hsource (conj Hlabels (conj Hempty Hmem))).
Qed.
End FetchOnlyReplay.
