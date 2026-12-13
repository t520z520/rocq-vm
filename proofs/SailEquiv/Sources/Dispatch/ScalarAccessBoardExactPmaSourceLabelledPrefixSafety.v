(** * Transfer a relaxed invariant at every boundary of an exact Sail run *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge RamWriteAdapter SailPhysicalBus
  SailScalarPhysicalBus MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness
  BoardMmioTrace ICacheBoundary DirectRelaxedBoard ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardMachinePmmLegalize
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardExactPmaSourceLabelledRelaxed
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule.

Import ListNotations.
Open Scope Z_scope.

Fixpoint sail_prefix_endpoint {B} (n : nat) (s : ST.regstate) (b : B)
    (rounds : list (bool * ST.regstate * B * list SailEvent)) : ST.regstate * B :=
  match n, rounds with
  | S k, (_, s', b', _) :: tail => sail_prefix_endpoint k s' b' tail
  | _, _ => (s, b)
  end.

Section OneReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Notation boundary := (scalar_exact_board_machine_pmm_boundary initial_ram disk sectors).
Local Notation replay := scalar_exact_board_source_labelled_schedule.

Lemma scalar_exact_board_source_labelled_replay_with_all_prefixes admissible
    s mem inputs rounds sf memf :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors admissible ->
  sail_macro_schedule (sail_scalar_physical_effects board) admissible s mem inputs rounds sf memf ->
  forall sys h,
    mem = memory sys ->
    boundary sys h s ->
    exists sysf hf observations,
      replay sys h observations sysf hf /\
      sail_schedule_outcomes (sail_scalar_physical_effects board) s mem inputs rounds
        (map (fun round => macro_boundary_outcome (fst round)) observations) /\
      forall n,
        let '(sp, bp) := sail_prefix_endpoint n s mem rounds in
        exists sysp hp,
          replay sys h (firstn n observations) sysp hp /\
          boundary sysp hp sp /\ bp = memory sysp.
Proof.
  intro Hmatch.
  induction 1 as [s mem | s mem i waiting s1 mem1 trace inputs rounds sf memf
    Hadmit Hrun Htail IH]; intros sys h Hmem Hboundary; subst mem.
  - exists sys, h, []. split; [constructor|]. split; [constructor|].
    intros [|n]; simpl; exists sys, h; (split; [constructor|now split]).
  - destruct (Hmatch i sys h s waiting s1 mem1 trace Hboundary Hadmit Hrun)
      as (sys1 & h1 & observation & Hmemory & Hnext & Hround & Hlabel).
    destruct (IH sys1 h1 Hmemory Hnext) as (sysf & hf & observations & Hsteps & Houtcomes & Hprefix).
    exists sysf, hf, ((observation, board_mmio_trace board (macro_bus_trace observation)) :: observations).
    split; [econstructor; [exact Hround|exact Hsteps]|].
    split; [econstructor; [exact Hrun|exact Hlabel|exact Houtcomes]|].
    intros [|n]; simpl.
    + exists sys, h. split; [constructor|now split].
    + specialize (Hprefix n).
      destruct (sail_prefix_endpoint n s1 mem1 rounds) as [sp bp].
      destruct Hprefix as (sysp & hp & Hpre & Hbound & Hmem).
      exists sysp, hp. split; [econstructor; eassumption|now split].
Qed.

Theorem scalar_exact_board_source_labelled_safety_at_all_prefixes admissible
    (safe : ST.regstate -> SailPhysicalMemory -> list (HartMacroObservation * list BusTxn) -> Prop) :
  let reset := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let reset_hart := scalar_board_reset_hart in
  let reset_regs :=
    scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors admissible ->
  (forall sys h regs observations,
    clos_refl_trans SysState (relaxed_sail_board_step board) reset sys ->
    scalar_exact_board_source_labelled_schedule reset reset_hart observations sys h ->
    boundary sys h regs ->
    safe regs (memory sys) observations) ->
  forall inputs rounds final mem labels,
    sail_macro_schedule (sail_scalar_physical_effects board) admissible
      reset_regs (memory reset) inputs rounds final mem ->
    sail_schedule_outcomes (sail_scalar_physical_effects board)
      reset_regs (memory reset) inputs rounds labels ->
    exists observations,
      labels = map (fun round => macro_boundary_outcome (fst round)) observations /\
      forall n,
        let '(sp, bp) := sail_prefix_endpoint n reset_regs (memory reset) rounds in
        safe sp bp (firstn n observations).
Proof.
  intros reset reset_hart reset_regs Hmatch Hsafe inputs rounds final mem labels Hrun Hlabels.
  assert (Hinitial : boundary reset reset_hart reset_regs).
  { split.
    - split; [apply rt_refl|]. split; [apply icache_byte_matches_ram_empty|].
      apply scalar_exact_board_boundary_from_reset. lia.
    - exact (scalar_exact_board_reset_machine_pmm_disabled 0x80000000). }
  destruct (scalar_exact_board_source_labelled_replay_with_all_prefixes admissible reset_regs (memory reset)
    inputs rounds final mem Hmatch Hrun reset reset_hart eq_refl Hinitial)
    as (sysf & hf & observations & Hreplay & Houtcomes & Hprefix).
  exists observations. split.
  - eapply sail_schedule_outcomes_unique; eassumption.
  - intro n. specialize (Hprefix n).
    destruct (sail_prefix_endpoint n reset_regs (memory reset) rounds) as [sp bp].
    destruct Hprefix as (sysp & hp & Hpre & Hbound & ->).
    eapply Hsafe; [|exact Hpre|exact Hbound].
    now apply scalar_exact_board_source_labelled_schedule_in_relaxed_board in Hpre.
Qed.
Corollary scalar_exact_board_certified_safety_at_all_prefixes admissible
    (safe : ST.regstate -> SailPhysicalMemory -> list (HartMacroObservation * list BusTxn) -> Prop) :
  let reset := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let reset_regs :=
    scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors admissible ->
  (forall sys h regs observations,
    clos_refl_trans SysState (relaxed_sail_board_step board) reset sys ->
    replay reset scalar_board_reset_hart observations sys h ->
    boundary sys h regs ->
    safe regs (memory sys) observations) ->
  forall inputs rounds final mem labels,
    sail_macro_schedule (sail_scalar_physical_effects board)
      (fun i s m => scalar_pmp_slot16_not_tor_locked s ->
        admissible i s m /\ scalar_pmp_slot16_round_safe 0x80000000 i s m)
      reset_regs (memory reset) inputs rounds final mem ->
    sail_schedule_outcomes (sail_scalar_physical_effects board)
      reset_regs (memory reset) inputs rounds labels ->
    exists observations,
      labels = map (fun round => macro_boundary_outcome (fst round)) observations /\
      Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
      scalar_pmp_slot16_not_tor_locked final /\
      forall n,
        let '(sp, bp) := sail_prefix_endpoint n reset_regs (memory reset) rounds in
        safe sp bp (firstn n observations).
Proof.
  intros reset reset_regs Hmatch Hsafe inputs rounds final mem labels Hrun Hlabels.
  destruct (scalar_exact_board_schedule_from_reset_with_slot16_round_certificates
    0x80000000 _ _ _ _ _ _ Hrun) as (Hschedule & Htraces & Hfinal).
  destruct (scalar_exact_board_source_labelled_safety_at_all_prefixes admissible safe
    Hmatch Hsafe inputs rounds final mem labels Hschedule Hlabels)
    as (observations & Hagree & Hprefix).
  exists observations. exact (conj Hagree (conj Htraces (conj Hfinal Hprefix))).
Qed.
End OneReplay.
