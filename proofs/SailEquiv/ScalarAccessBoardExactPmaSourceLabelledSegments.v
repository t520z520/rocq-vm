(** * Replay two exact Sail segments through a shared source boundary *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM Interface.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge RamWriteAdapter SailPhysicalBus
  SailScalarPhysicalBus MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness
  DirectRelaxedBoard ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardMachinePmmLegalize
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaSourceLabelledPrefixSafety
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaPrefixCertificate.

Import ListNotations.
Open Scope Z_scope.

Section Segments.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Notation boundary := (scalar_exact_board_machine_pmm_boundary initial_ram disk sectors).
Local Notation replay := scalar_exact_board_source_labelled_schedule.

Theorem scalar_exact_board_replay_at_sail_schedule_cut admissible
    s mem inputs rounds sf memf labels sys h n :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors admissible ->
  sail_macro_schedule (sail_scalar_physical_effects board) admissible s mem inputs rounds sf memf ->
  sail_schedule_outcomes (sail_scalar_physical_effects board) s mem inputs rounds labels ->
  mem = memory sys ->
  boundary sys h s ->
  exists sysp hp sysf hf before after,
    replay sys h before sysp hp /\
    replay sysp hp after sysf hf /\
    firstn n labels = map (fun round => macro_boundary_outcome (fst round)) before /\
    skipn n labels = map (fun round => macro_boundary_outcome (fst round)) after /\
    (let '(sp, bp) := sail_prefix_endpoint n s mem rounds in
     boundary sysp hp sp /\ bp = memory sysp) /\
    boundary sysf hf sf /\ memf = memory sysf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sysp /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sysp sysf.
Proof.
  intros Hmatch Hschedule Hlabels Hmem Hbound.
  pose proof (sail_macro_schedule_split_at_prefix_endpoint
    (sail_scalar_physical_effects board) admissible s mem inputs rounds sf memf labels n
      Hschedule Hlabels) as Hsplit.
  destruct (sail_prefix_endpoint n s mem rounds) as [sp bp].
  destruct Hsplit as (Hpref & Hprelabels & Hsuf & Hsuflabels).
  destruct (scalar_exact_board_source_labelled_replay_with_matcher initial_ram disk sectors
    admissible s mem _ _ sp bp Hmatch Hpref sys h Hmem Hbound)
    as (sysp & hp & before & Hbefore & Hbefore_labels & Hrel_pre & Hboundary & Hbefore_mem).
  destruct (scalar_exact_board_source_labelled_replay_with_matcher initial_ram disk sectors
    admissible sp bp _ _ sf memf Hmatch Hsuf sysp hp Hbefore_mem Hboundary)
    as (sysf & hf & after & Hafter & Hafter_labels & Hrel_post & Hfinal & Hfinal_mem).
  exists sysp, hp, sysf, hf, before, after.
  split; [exact Hbefore|]. split; [exact Hafter|].
  split; [eapply sail_schedule_outcomes_unique; eassumption|].
  split; [eapply sail_schedule_outcomes_unique; eassumption|].
  exact (conj (conj Hboundary Hbefore_mem)
    (conj Hfinal (conj Hfinal_mem (conj Hrel_pre Hrel_post)))).
Qed.
End Segments.
