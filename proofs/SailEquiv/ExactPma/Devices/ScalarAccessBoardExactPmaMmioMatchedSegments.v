(** * Replay certified MMIO segments at their common exact boundary *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM Interface.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness
  DirectRelaxedBoard ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaMmioCertifiedCut
  ScalarAccessBoardExactPmaPrefixCertificate ScalarAccessBoardExactPmaSourceLabelledPrefixSafety.

Open Scope Z_scope.

Section MatchedSegments.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Notation board := ScalarAccessBoardExactPmaMmioTraceReplay.board.
Local Notation handle := ScalarAccessBoardExactPmaMmioTraceReplay.handle.
Local Notation memory := ScalarAccessBoardExactPmaMmioTraceReplay.board_memory.
Local Notation boundary := (scalar_exact_board_machine_pmm_boundary initial_ram disk sectors).
Local Notation replay := (scalar_exact_board_mmio_trace_schedule initial_ram disk sectors).
Local Notation labels_of := (map (fun round => macro_boundary_outcome (fst round))).

Theorem scalar_exact_board_match_certified_mmio_segments admissible
    s mem inputs rounds sf memf labels sys h n :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors admissible ->
  sail_macro_schedule handle
    (fun i st m => scalar_pmp_slot16_not_tor_locked st ->
      admissible i st m /\ scalar_pmp_slot16_round_safe 0x80000000 i st m)
    s mem inputs rounds sf memf ->
  sail_schedule_outcomes handle s mem inputs rounds labels ->
  scalar_pmp_slot16_not_tor_locked s ->
  mem = memory sys ->
  boundary sys h s ->
  let '(sp, bp) := sail_prefix_endpoint n s mem rounds in
  exists sysp hp sysf hf before after,
    replay sys h s (firstn n inputs) (firstn n rounds) before sysp hp /\
    replay sysp hp sp (skipn n inputs) (skipn n rounds) after sysf hf /\
    firstn n labels = labels_of before /\ skipn n labels = labels_of after /\
    boundary sysp hp sp /\ bp = memory sysp /\ scalar_pmp_slot16_not_tor_locked sp /\
    boundary sysf hf sf /\ memf = memory sysf /\ scalar_pmp_slot16_not_tor_locked sf /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sysp /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sysp sysf.
Proof.
  intros Hmatch Hcert Hlabels Hguard Hmem Hbound.
  destruct (scalar_exact_board_schedule_with_slot16_round_certificates 0x80000000 admissible
    s mem inputs rounds sf memf Hcert Hguard) as (Hschedule & Hsafe & Hfinal_guard).
  pose proof (sail_scalar_safe_schedule_prefix_preserves_slot16 0x80000000
    s mem inputs rounds labels n Hlabels Hsafe Hguard) as Hcut_guard.
  pose proof (sail_macro_schedule_split_at_prefix_endpoint handle admissible
    s mem inputs rounds sf memf labels n Hschedule Hlabels) as Hcut.
  destruct (sail_prefix_endpoint n s mem rounds) as [sp bp].
  destruct Hcut as (Hprefix & Hprefix_labels & Hsuffix & Hsuffix_labels).
  destruct (scalar_exact_board_replay_mmio_trace_schedule_with_matcher initial_ram disk sectors
    admissible s mem _ _ sp bp Hmatch Hprefix sys h Hmem Hbound)
    as (sysp & hp & before & Hbefore & Hmid & Hmid_mem).
  destruct (scalar_exact_board_replay_mmio_trace_schedule_with_matcher initial_ram disk sectors
    admissible sp bp _ _ sf memf Hmatch Hsuffix sysp hp Hmid_mem Hmid)
    as (sysf & hf & after & Hafter & Hfinal & Hfinal_mem).
  pose proof (scalar_exact_board_mmio_trace_schedule_projects_outcomes initial_ram disk sectors
    sys h s _ _ before sysp hp Hbefore) as Hbefore_labels.
  pose proof (scalar_exact_board_mmio_trace_schedule_projects_outcomes initial_ram disk sectors
    sysp hp sp _ _ after sysf hf Hafter) as Hafter_labels.
  exists sysp, hp, sysf, hf, before, after.
  split; [exact Hbefore|]. split; [exact Hafter|].
  split.
  { rewrite Hmem in Hprefix_labels. eapply sail_schedule_outcomes_unique; eassumption. }
  split.
  { rewrite Hmid_mem in Hsuffix_labels. eapply sail_schedule_outcomes_unique; eassumption. }
  split; [exact Hmid|]. split; [exact Hmid_mem|]. split; [exact Hcut_guard|].
  split; [exact Hfinal|]. split; [exact Hfinal_mem|]. split; [exact Hfinal_guard|].
  split; [exact Hsafe|]. split.
  - exact (scalar_exact_board_mmio_trace_schedule_is_relaxed initial_ram disk sectors
      sys h s _ _ before sysp hp Hbefore).
  - exact (scalar_exact_board_mmio_trace_schedule_is_relaxed initial_ram disk sectors
      sysp hp sp _ _ after sysf hf Hafter).
Qed.
End MatchedSegments.
