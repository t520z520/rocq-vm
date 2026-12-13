(** Architectural safety at each boundary of a certified generated Sail RAM schedule. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  MacroSchedule SeqMacroOutcome BoardMmioTrace RamWriteAdapter SailPhysicalBus SailScalarPhysicalBus
  DirectRelaxedBoard DirectRelaxedMacro
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaRamOutcomeScheduleAppend
  ScalarAccessBoardExactPmaRamOutcomeRelaxedTrace
  ScalarAccessBoardExactPmaRamOutcomeSailRelaxed.

Open Scope Z_scope.

Section BoundarySafety.
Context `{FloatOps}.
Context (ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Notation exact_boundary := (scalar_exact_board_fetch_fault_invariant ram disk sectors).

Context (invariant : SysState -> HartState -> Prop).
Context (source_safe : HartOutcome -> list BusTxn -> Prop).
Context (sail_safe : ST.regstate -> SailPhysicalMemory -> Prop).

Hypothesis relaxed_round_safe : forall sys h obs sys' h',
  invariant sys h ->
  scalar_exact_board_ram_relaxed_trace_round sys h obs sys' h' ->
  invariant sys' h' /\
  source_safe (macro_boundary_outcome obs) (board_mmio_trace board (macro_bus_trace obs)).

Hypothesis related_boundary_safe : forall sys h s,
  invariant sys h -> exact_boundary sys h s -> sail_safe s (memory sys).

Local Definition safe_round
    (boundary : bool * ST.regstate * SailPhysicalMemory * list SailEvent)
    (obs : HartMacroObservation) : Prop :=
  let '(_, s, mem, _) := boundary in
  sail_safe s mem /\
  source_safe (macro_boundary_outcome obs) (board_mmio_trace board (macro_bus_trace obs)).

Lemma scalar_exact_board_ram_outcome_schedule_transfers_boundary_safety
    sys h s inputs boundaries observations sysf hf :
  scalar_exact_board_ram_outcome_schedule ram disk sectors
    sys h s inputs boundaries observations sysf hf ->
  exact_boundary sys h s -> invariant sys h ->
  Forall2 safe_round boundaries observations /\
  invariant sysf hf /\ sail_safe (scalar_ram_outcome_last_state s boundaries) (memory sysf).
Proof.
  induction 1 as [sys h s | sys h s i waiting sys1 h1 s1 trace obs
    inputs boundaries observations sysf hf Hrun Hround Hrest IH]; intros Hexact Hsafe.
  - split; [constructor|]. split; [exact Hsafe|].
    exact (related_boundary_safe sys h s Hsafe Hexact).
  - destruct Hround as [Hsource _ Hclocked Hboundary _].
    assert (Hexact1 : exact_boundary sys1 h1 s1) by exact Hboundary.
    assert (Hfirst : scalar_exact_board_ram_relaxed_trace_round sys h obs sys1 h1).
    { unfold scalar_exact_board_ram_relaxed_trace_round.
      split.
      - apply ScalarAccessBoardExactPmaRamOutcomeRelaxedTrace.direct_macro_has_relaxed_trace. exact Hsource.
      - destruct Hclocked as [[Hsilent _ _] _].
        exact (sail_board_silent_schedule_in_relaxed_board board sys sys1
          eq_refl Hsilent). }
    destruct (relaxed_round_safe sys h obs sys1 h1 Hsafe Hfirst)
      as [Hnext Hobs].
    destruct (IH Hexact1 Hnext) as (Htail & Hfinal & Hfinal_safe).
    split.
    + constructor; [|exact Htail].
      exact (conj (related_boundary_safe sys1 h1 s1 Hnext Hexact1) Hobs).
    + exact (conj Hfinal Hfinal_safe).
Qed.

Theorem scalar_exact_board_certified_sail_schedule_transfers_boundary_safety
    sys h s inputs boundaries observations sysf hf admissible sail_boundaries sf memf :
  scalar_exact_board_ram_outcome_schedule ram disk sectors
    sys h s inputs boundaries observations sysf hf ->
  sail_macro_schedule (sail_scalar_physical_effects board) admissible
    s (memory sys) inputs sail_boundaries sf memf ->
  exact_boundary sys h s -> invariant sys h ->
  Forall2 safe_round sail_boundaries observations /\ invariant sysf hf /\ sail_safe sf memf.
Proof.
  intros Htyped Hsail Hexact Hsafe.
  destruct (scalar_exact_board_certified_sail_schedule_has_relaxed_trace
    ram disk sectors sys h s inputs boundaries observations sysf hf
    admissible sail_boundaries sf memf Htyped Hsail)
    as (Hbounds & Hstate & Hmem & _).
  rewrite Hbounds, Hstate, Hmem.
  exact (scalar_exact_board_ram_outcome_schedule_transfers_boundary_safety
    sys h s inputs boundaries observations sysf hf Htyped Hexact Hsafe).
Qed.
End BoundarySafety.
