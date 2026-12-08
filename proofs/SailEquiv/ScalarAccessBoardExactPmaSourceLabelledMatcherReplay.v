(** * Replay exact source transaction lists from arbitrary observed round matchers *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM Interface.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailMacroOutcome BoundaryOutcomeAgreement
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome ScheduledOutcomeUniqueness MacroSchedule
  BoardMmioTrace DirectRelaxedBoard ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection ICacheBoundary ScalarAccessPointerMask
  ScalarAccessBoardMachinePmmLegalize ScalarAccessBoardExactPmaBoundary
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule.

Import ListNotations.
Open Scope Z_scope.

Section SourceLabelledReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Definition scalar_exact_board_source_labelled_matcher
    (admissible : macro_input -> ST.regstate -> SailPhysicalMemory -> Prop) : Prop :=
  forall i sys h s waiting s' mem' trace,
    boundary sys h s ->
    admissible i s (board_memory sys) ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s (board_memory sys) waiting s' mem' trace ->
    exists sys' h' obs,
      mem' = board_memory sys' /\ boundary sys' h' s' /\
      scalar_exact_board_source_labelled_round sys h obs sys' h' /\
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s (board_memory sys) waiting trace (macro_boundary_outcome obs).

Lemma scalar_exact_board_source_labelled_matcher_union left right :
  scalar_exact_board_source_labelled_matcher left ->
  scalar_exact_board_source_labelled_matcher right ->
  scalar_exact_board_source_labelled_matcher (fun i s m => left i s m \/ right i s m).
Proof.
  intros Hleft Hright i sys h s waiting sf memf trace Hboundary [Hphase | Hphase] Hrun.
  - exact (Hleft i sys h s waiting sf memf trace Hboundary Hphase Hrun).
  - exact (Hright i sys h s waiting sf memf trace Hboundary Hphase Hrun).
Qed.

Lemma scalar_exact_board_source_labelled_matcher_from_mmio admissible :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors admissible ->
  scalar_exact_board_source_labelled_matcher admissible.
Proof.
  intros Hmatch i sys h s waiting s' mem' trace Hboundary Hadmit Hrun.
  destruct (Hmatch i sys h s waiting s' mem' trace Hboundary Hadmit Hrun)
    as (sys' & h' & obs & Hmem & Hnext & Hround).
  assert (Hone : scalar_exact_board_mmio_trace_schedule initial_ram disk sectors
      sys h s [i] [(waiting, s', board_memory sys', trace)]
      [(obs, board_mmio_trace board (macro_bus_trace obs))] sys' h').
  { econstructor; [|exact Hround | constructor].
    rewrite Hmem in Hrun. exact Hrun. }
  pose proof (scalar_exact_board_mmio_trace_schedule_projects_source
    initial_ram disk sectors _ _ _ _ _ _ _ _ Hone) as Hsource.
  pose proof (scalar_exact_board_mmio_trace_schedule_projects_outcomes
    initial_ram disk sectors _ _ _ _ _ _ _ _ Hone) as Houtcome.
  exists sys', h', obs. split; [exact Hmem|]. split; [exact Hnext|]. split.
  - inversion Hsource as [|sys0 h0 observation sys1 h1 tail sysf hf Hsource_round Hsource_tail]; subst.
    inversion Hsource_tail; subst. exact Hsource_round.
  - inversion Houtcome; subst. assumption.
Qed.

Theorem scalar_exact_board_source_labelled_replay_with_matcher admissible
    s mem inputs boundaries sf memf :
  scalar_exact_board_source_labelled_matcher admissible ->
  sail_macro_schedule handle admissible s mem inputs boundaries sf memf ->
  forall sys h,
    mem = board_memory sys -> boundary sys h s ->
    exists sysf hf observations,
      scalar_exact_board_source_labelled_schedule sys h observations sysf hf /\
      sail_schedule_outcomes handle s mem inputs boundaries
        (map (fun round => macro_boundary_outcome (fst round)) observations) /\
      clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf /\
      boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intro Hmatch.
  induction 1 as [s mem | s mem i waiting si mi trace xs bs final final_mem Hadmit Hrun Hrest IH];
    intros sys h Hmem Hboundary; subst mem.
  - exists sys, h, []. split; [constructor|]. split; [constructor|].
    split; [apply rt_refl|now split].
  - destruct (Hmatch i sys h s waiting si mi trace Hboundary Hadmit Hrun)
      as (sys' & h' & obs & Hmemory & Hnext & Hsource & Hobs).
    destruct (IH sys' h' Hmemory Hnext) as (sysf & hf & observations & Htail & Houtcomes & Hrelaxed & Hfinal).
    exists sysf, hf, ((obs, board_mmio_trace board (macro_bus_trace obs)) :: observations).
    split; [econstructor; [exact Hsource | exact Htail]|].
    split; [econstructor; [exact Hrun | exact Hobs | exact Houtcomes]|].
    split; [|exact Hfinal].
    eapply rt_trans; [|exact Hrelaxed].
    apply sail_board_silent_schedule_in_relaxed_board; [reflexivity|exact (proj2 Hsource)].
Qed.

Theorem scalar_exact_board_source_labelled_replay_from_reset admissible
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  scalar_exact_board_source_labelled_matcher admissible ->
  sail_macro_schedule handle
    (fun i s m => scalar_pmp_slot16_not_tor_locked s ->
      admissible i s m /\ scalar_pmp_slot16_round_safe 0x80000000 i s m)
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_source_labelled_schedule sys0 h0 observations sysf hf /\
    sail_schedule_outcomes handle s0 (board_memory sys0) inputs boundaries
      (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) boundaries /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros sys0 h0 s0 Hmatch Hschedule.
  destruct (scalar_exact_board_schedule_from_reset_with_slot16_round_certificates
    0x80000000 _ _ _ _ _ _ Hschedule) as (Hinputs & Hsafe & Hslot).
  assert (Hinitial : boundary sys0 h0 s0).
  { split.
    - split; [apply rt_refl|]. split; [apply icache_byte_matches_ram_empty|].
      apply (scalar_exact_board_boundary_from_reset 0x80000000 initial_ram disk sectors).
      split; [change (Lt <> Gt); discriminate | exact (Z.le_refl 0x80000000)].
    - exact (scalar_exact_board_reset_machine_pmm_disabled 0x80000000). }
  destruct (scalar_exact_board_source_labelled_replay_with_matcher admissible s0
    (board_memory sys0) inputs boundaries sf memf Hmatch Hinputs sys0 h0 eq_refl Hinitial)
    as (sysf & hf & observations & Hsource & Houtcomes & Hrelaxed & Hboundary & Hmem).
  exists sysf, hf, observations.
  exact (conj Hsource (conj Houtcomes (conj Hrelaxed (conj Hboundary (conj Hmem (conj Hsafe Hslot)))))).
Qed.

End SourceLabelledReplay.
