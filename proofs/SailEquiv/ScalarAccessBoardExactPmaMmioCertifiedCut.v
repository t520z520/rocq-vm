(** * A cut of a certified MMIO schedule preserves the PMP guard and trace safety *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM Interface.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro
  SailScalarPhysicalBus MacroSchedule ScheduledOutcomeUniqueness DirectRelaxedBoard
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaMmioScheduleCut ScalarAccessBoardExactPmaSourceLabelledPrefixSafety.

Open Scope Z_scope.

Theorem sail_scalar_safe_schedule_prefix_preserves_slot16 ram_size
    s mem inputs rounds labels n :
  sail_schedule_outcomes (sail_scalar_physical_effects (sail_rva20s64_board_config ram_size))
    s mem inputs rounds labels ->
  Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds ->
  scalar_pmp_slot16_not_tor_locked s ->
  scalar_pmp_slot16_not_tor_locked (fst (sail_prefix_endpoint n s mem rounds)).
Proof.
  intro Hrun. revert n.
  induction Hrun as [s mem | s mem i waiting si mi trace inputs rounds label labels Hstep Hlabel Htail IH];
    intros n Hsafe Hguard.
  - now destruct n.
  - destruct n as [|n]; [exact Hguard|].
    cbn [sail_prefix_endpoint].
    inversion Hsafe as [|r rs Htrace Hrest]; subst.
    apply IH; [exact Hrest|].
    unfold sail_macro_step in Hstep.
    exact (sail_scalar_trace_preserves_pmp_slot16 _ _ _ _ _ _ _ Hstep Htrace Hguard).
Qed.

Section CertifiedCut.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Notation board := ScalarAccessBoardExactPmaMmioTraceReplay.board.
Local Notation handle := ScalarAccessBoardExactPmaMmioTraceReplay.handle.
Local Notation memory := ScalarAccessBoardExactPmaMmioTraceReplay.board_memory.
Local Notation replay := (scalar_exact_board_mmio_trace_schedule initial_ram disk sectors).
Local Notation safe := (fun round => Forall scalar_pmp_slot16_event_safe (snd round)).

Theorem scalar_exact_board_mmio_certified_cut sys h s inputs rounds observations sysf hf n :
  replay sys h s inputs rounds observations sysf hf ->
  Forall safe rounds ->
  scalar_pmp_slot16_not_tor_locked s ->
  let '(sp, bp) := sail_prefix_endpoint n s (memory sys) rounds in
  exists sysp hp,
    bp = memory sysp /\
    replay sys h s (firstn n inputs) (firstn n rounds) (firstn n observations) sysp hp /\
    replay sysp hp sp (skipn n inputs) (skipn n rounds) (skipn n observations) sysf hf /\
    Forall safe (firstn n rounds) /\ Forall safe (skipn n rounds) /\
    scalar_pmp_slot16_not_tor_locked sp /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sysp /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sysp sysf.
Proof.
  intros Hreplay Hsafe Hguard.
  pose proof (scalar_exact_board_mmio_trace_schedule_projects_outcomes initial_ram disk sectors
    sys h s inputs rounds observations sysf hf Hreplay) as Hrun.
  pose proof (sail_scalar_safe_schedule_prefix_preserves_slot16 0x80000000
    s (memory sys) inputs rounds _ n Hrun Hsafe Hguard) as Hguard_cut.
  pose proof (scalar_exact_board_mmio_trace_schedule_split initial_ram disk sectors
    sys h s inputs rounds observations sysf hf Hreplay n) as Hcut.
  assert (Hsafety : Forall safe (firstn n rounds) /\ Forall safe (skipn n rounds)).
  { apply Forall_app. now rewrite firstn_skipn. }
  destruct (sail_prefix_endpoint n s (memory sys) rounds) as [sp bp].
  destruct Hcut as (sysp & hp & Hmemory & Hpre & Hpost).
  destruct Hsafety as (Hsafe_pre & Hsafe_post).
  exists sysp, hp. split; [exact Hmemory|]. split; [exact Hpre|]. split; [exact Hpost|].
  split; [exact Hsafe_pre|]. split; [exact Hsafe_post|]. split; [exact Hguard_cut|].
  split.
  - eapply scalar_exact_board_mmio_trace_schedule_is_relaxed. exact Hpre.
  - eapply scalar_exact_board_mmio_trace_schedule_is_relaxed. exact Hpost.
Qed.
End CertifiedCut.
