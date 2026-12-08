(** * Source boundary agreement after actual fetch-only reset replay *)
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
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardMachinePmmLegalize
  ScalarAccessBoardExactPmaFetchOnlyReplay.

Import ListNotations.
Open Scope Z_scope.

Section FetchOnlyReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Notation handle := ScalarAccessBoardExactPmaFetchOnlyReplay.handle.
Local Notation board_memory := ScalarAccessBoardExactPmaFetchOnlyReplay.board_memory.
Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Theorem scalar_exact_board_replay_fetch_only_endpoint_from_reset admissible inputs boundaries sf memf :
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
    R_scalar_exact_board_boundary 0x80000000 sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys h s Hmatch Hschedule.
  assert (Hinitial : boundary sys h s).
  { split; [apply rt_refl|].
    split; [apply icache_byte_matches_ram_empty|].
    apply scalar_exact_board_boundary_from_reset.
    lia. }
  destruct (scalar_exact_board_replay_fetch_only_schedule initial_ram disk sectors admissible _ _ _ _ _ _
    Hmatch Hschedule sys h eq_refl Hinitial
    (scalar_exact_board_reset_machine_pmm_disabled 0x80000000))
    as (sysf & hf & observations & Hsource & Hlabels & Hempty & (_ & _ & Hboundary) & _ & Hmem).
  exists sysf, hf, observations.
  exact (conj Hsource (conj Hlabels (conj Hempty (conj Hboundary Hmem)))).
Qed.
End FetchOnlyReplay.
