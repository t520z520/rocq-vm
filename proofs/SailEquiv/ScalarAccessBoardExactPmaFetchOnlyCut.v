(** * Source boundary agreement at a cut through an actual fetch-only schedule *)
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
  ScalarAccessBoardExactPmaFetchOnlyReplay ScalarAccessBoardExactPmaPrefixCertificate
  ScalarAccessBoardExactPmaSourceLabelledPrefixSafety.

Import ListNotations.
Open Scope Z_scope.

Section FetchOnlyReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Notation handle := ScalarAccessBoardExactPmaFetchOnlyReplay.handle.
Local Notation board_memory := ScalarAccessBoardExactPmaFetchOnlyReplay.board_memory.
Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Theorem scalar_exact_board_replay_fetch_only_cut_from_reset admissible inputs boundaries sf memf labels n :
  let sys := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  scalar_exact_board_fetch_only_outcome_matcher initial_ram disk sectors admissible ->
  sail_macro_schedule handle admissible s (board_memory sys) inputs boundaries sf memf ->
  sail_schedule_outcomes handle s (board_memory sys) inputs boundaries labels ->
  exists sysp hp sysf hf before after,
    scalar_exact_board_source_labelled_schedule sys h before sysp hp /\
    scalar_exact_board_source_labelled_schedule sysp hp after sysf hf /\
    map (fun round => macro_boundary_outcome (fst round)) before = firstn n labels /\
    map (fun round => macro_boundary_outcome (fst round)) after = skipn n labels /\
    Forall (fun round => snd round = []) (before ++ after) /\
    (let '(sp, bp) := sail_prefix_endpoint n s (board_memory sys) boundaries in
     R_scalar_exact_board_boundary 0x80000000 sysp hp sp /\ bp = board_memory sysp) /\
    R_scalar_exact_board_boundary 0x80000000 sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys h s Hmatch Hschedule Hlabels.
  assert (Hinitial : boundary sys h s).
  { split; [apply rt_refl|].
    split; [apply icache_byte_matches_ram_empty|].
    apply scalar_exact_board_boundary_from_reset.
    lia. }
  pose proof (sail_macro_schedule_split_at_prefix_endpoint handle admissible
    s (board_memory sys) inputs boundaries sf memf labels n Hschedule Hlabels) as Hsplit.
  destruct (sail_prefix_endpoint n s (board_memory sys) boundaries) as [sp bp].
  destruct Hsplit as (Hbefore & Hbefore_labels & Hafter & Hafter_labels).
  destruct (scalar_exact_board_replay_fetch_only_schedule initial_ram disk sectors admissible
    s (board_memory sys) _ _ sp bp Hmatch Hbefore sys h eq_refl Hinitial
    (scalar_exact_board_reset_machine_pmm_disabled 0x80000000))
    as (sysp & hp & before & Hsource_before & Hobs_before & Hempty_before & Hcut & Hcut_pmm & Hcut_mem).
  destruct (scalar_exact_board_replay_fetch_only_schedule initial_ram disk sectors admissible
    sp bp _ _ sf memf Hmatch Hafter sysp hp Hcut_mem Hcut Hcut_pmm)
    as (sysf & hf & after & Hsource_after & Hobs_after & Hempty_after & Hfinal & _ & Hfinal_mem).
  destruct Hcut as (_ & _ & Hcut).
  destruct Hfinal as (_ & _ & Hfinal).
  exists sysp, hp, sysf, hf, before, after.
  split; [exact Hsource_before|]. split; [exact Hsource_after|].
  split; [eapply sail_schedule_outcomes_unique; eassumption|].
  split; [eapply sail_schedule_outcomes_unique; eassumption|].
  split; [apply Forall_app; split; assumption|].
  exact (conj (conj Hcut Hcut_mem) (conj Hfinal Hfinal_mem)).
Qed.
End FetchOnlyReplay.
