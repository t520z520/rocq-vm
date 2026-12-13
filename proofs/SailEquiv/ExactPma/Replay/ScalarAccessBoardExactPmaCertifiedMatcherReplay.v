(** * Ordered reset replay for any matcher with per-round slot 16 certificates *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus SailScalarPhysicalBus
  SailBridge MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness DirectRelaxedBoard
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaMmioTraceReplay ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessPmpSlot16CertifiedSchedule.

Open Scope Z_scope.

Section CertifiedMatcherReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Lemma scalar_exact_board_mmio_trace_matcher_union left right :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors left ->
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors right ->
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (fun i s m => left i s m \/ right i s m).
Proof.
  intros Hleft Hright i sys h s waiting sf memf trace Hboundary [Hphase | Hphase] Hrun.
  - exact (Hleft i sys h s waiting sf memf trace Hboundary Hphase Hrun).
  - exact (Hright i sys h s waiting sf memf trace Hboundary Hphase Hrun).
Qed.

Lemma scalar_exact_board_strengthen_mmio_certificates
    (phase admissible : macro_input -> ST.regstate -> SailPhysicalMemory -> Prop)
    s mem inputs boundaries sf memf :
  (forall i st m, scalar_pmp_slot16_not_tor_locked st -> phase i st m ->
    admissible i st m /\ scalar_pmp_slot16_round_safe 0x80000000 i st m) ->
  sail_macro_schedule handle phase s mem inputs boundaries sf memf ->
  sail_macro_schedule handle
    (fun i st m => scalar_pmp_slot16_not_tor_locked st ->
      admissible i st m /\ scalar_pmp_slot16_round_safe 0x80000000 i st m)
    s mem inputs boundaries sf memf.
Proof.
  intro Hcertify.
  induction 1 as [s mem | s mem i waiting si mi trace inputs boundaries sf mf Hadmit Hrun Hrest IH].
  - constructor.
  - econstructor.
    + intro Hslot. exact (Hcertify i s mem Hslot Hadmit).
    + exact Hrun.
    + exact IH.
Qed.

Lemma scalar_exact_board_mmio_macro_schedule_append admissible
    s mem inputs boundaries middle middle_mem tail_inputs tail_boundaries sf memf :
  sail_macro_schedule handle admissible s mem inputs boundaries middle middle_mem ->
  sail_macro_schedule handle admissible middle middle_mem tail_inputs tail_boundaries sf memf ->
  sail_macro_schedule handle admissible s mem
    (inputs ++ tail_inputs) (boundaries ++ tail_boundaries) sf memf.
Proof.
  induction 1 as [s mem | s mem i waiting si mi trace xs bs last last_mem Hadmit Hrun Hrest IH].
  - exact (fun Htail => Htail).
  - intro Htail. cbn. econstructor; [exact Hadmit | exact Hrun | exact (IH Htail)].
Qed.

Theorem scalar_exact_board_replay_mmio_from_reset_with_certified_matcher admissible
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors admissible ->
  sail_macro_schedule handle
    (fun i s m => scalar_pmp_slot16_not_tor_locked s ->
      admissible i s m /\ scalar_pmp_slot16_round_safe 0x80000000 i s m)
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_mmio_trace_schedule initial_ram disk sectors sys0 h0 s0
      inputs boundaries observations sysf hf /\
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
  destruct (scalar_exact_board_replay_mmio_trace_schedule_from_reset_with_matcher
    initial_ram disk sectors admissible inputs boundaries sf memf Hmatch Hinputs)
    as (sysf & hf & observations & Hsteps & Hrelaxed & Hboundary & Hmem).
  pose proof (scalar_exact_board_mmio_trace_schedule_projects_outcomes initial_ram disk sectors
    sys0 h0 s0 inputs boundaries observations sysf hf Hsteps) as Houtcomes.
  exists sysf, hf, observations.
  exact (conj Hsteps (conj Houtcomes (conj Hrelaxed (conj Hboundary (conj Hmem (conj Hsafe Hslot)))))).
Qed.

End CertifiedMatcherReplay.
