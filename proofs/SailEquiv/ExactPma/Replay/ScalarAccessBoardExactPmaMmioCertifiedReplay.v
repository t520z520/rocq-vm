(** * Replay certified generated rounds with ordered source MMIO observations *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM Interface.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness
  DirectRelaxedBoard ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay.

Open Scope Z_scope.

Section CertifiedMmio.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Notation board := ScalarAccessBoardExactPmaMmioTraceReplay.board.
Local Notation handle := ScalarAccessBoardExactPmaMmioTraceReplay.handle.
Local Notation memory := ScalarAccessBoardExactPmaMmioTraceReplay.board_memory.
Local Notation boundary := (scalar_exact_board_machine_pmm_boundary initial_ram disk sectors).

Theorem scalar_exact_board_replay_certified_mmio_schedule admissible
    s mem inputs rounds sf memf labels sys h :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors admissible ->
  sail_macro_schedule handle
    (fun i st m => scalar_pmp_slot16_not_tor_locked st ->
      admissible i st m /\ scalar_pmp_slot16_round_safe 0x80000000 i st m)
    s mem inputs rounds sf memf ->
  sail_schedule_outcomes handle s mem inputs rounds labels ->
  scalar_pmp_slot16_not_tor_locked s ->
  mem = memory sys ->
  boundary sys h s ->
  exists sysf hf observations,
    scalar_exact_board_mmio_trace_schedule initial_ram disk sectors
      sys h s inputs rounds observations sysf hf /\
    labels = map (fun round => macro_boundary_outcome (fst round)) observations /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf /\
    boundary sysf hf sf /\ memf = memory sysf /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros Hmatch Hcert Hlabels Hguard Hmem Hbound.
  destruct (scalar_exact_board_schedule_with_slot16_round_certificates 0x80000000 admissible
    s mem inputs rounds sf memf Hcert Hguard) as (Hschedule & Hsafe & Hfinal_guard).
  destruct (scalar_exact_board_replay_mmio_trace_schedule_with_matcher initial_ram disk sectors
    admissible s mem inputs rounds sf memf Hmatch Hschedule sys h Hmem Hbound)
    as (sysf & hf & observations & Hreplay & Hfinal & Hfinal_mem).
  pose proof (scalar_exact_board_mmio_trace_schedule_projects_outcomes initial_ram disk sectors
    sys h s inputs rounds observations sysf hf Hreplay) as Hactual.
  exists sysf, hf, observations. split; [exact Hreplay|]. split.
  - rewrite Hmem in Hlabels. eapply sail_schedule_outcomes_unique; eassumption.
  - split.
    + exact (scalar_exact_board_mmio_trace_schedule_is_relaxed initial_ram disk sectors
        sys h s inputs rounds observations sysf hf Hreplay).
    + exact (conj Hfinal (conj Hfinal_mem (conj Hsafe Hfinal_guard))).
Qed.
End CertifiedMmio.
