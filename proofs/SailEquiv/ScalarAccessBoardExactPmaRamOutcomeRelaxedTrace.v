(** Relaxed source traces preserving the typed labels of an exact RAM schedule. *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import CLINT Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacro SeqMacroOutcome
  DirectRelaxedBoard DirectRelaxedMacro BoardMmioTrace
  ScalarAccessBoardExactPmaRamOutcomeSchedule.

Import ListNotations.
Open Scope Z_scope.

Section ExactRamRelaxedTrace.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Local Definition relaxed_macro_trace {B} irqs now (bus : BusSlaveRel B)
    h before observation h' after : Prop :=
  (exists cache,
    hart_labeled_macro_step translate_addr cfg irqs now bus h before observation
      (set_tlb h' cache) after /\ hart_tlb h' ⊆ cache) /\
  paired_steps cfg irqs now bus h before (macro_bus_trace observation) h' after.

Local Lemma direct_macro_has_relaxed_trace {B} irqs now (bus : BusSlaveRel B)
    h before observation h' after :
  hart_labeled_macro_step translate_addr_direct cfg irqs now bus h before observation h' after ->
  relaxed_macro_trace irqs now bus h before observation h' after.
Proof.
  intro Hdirect. split.
  - exact (direct_hart_macro_in_relaxed_cache _ _ _ _ _ _ _ _ _ Hdirect).
  - exact (direct_hart_macro_reproduced_by_relaxed_steps _ _ _ _ _ _ _ _ _ Hdirect).
Qed.

Definition scalar_exact_board_ram_relaxed_trace_round sys h observation sys' h' : Prop :=
  relaxed_macro_trace (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
    (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    h (sys_ram sys) observation h' (sys_ram sys') /\
  clos_refl_trans SysState (relaxed_sail_board_step board) sys sys'.

Inductive scalar_exact_board_ram_relaxed_trace_schedule :
    SysState -> HartState -> list (HartMacroObservation * list BusTxn) ->
    SysState -> HartState -> Prop :=
| ScalarRamRelaxedTraceDone sys h :
    scalar_exact_board_ram_relaxed_trace_schedule sys h [] sys h
| ScalarRamRelaxedTraceNext sys h observation sys' h' tail sysf hf :
    scalar_exact_board_ram_relaxed_trace_round sys h observation sys' h' ->
    scalar_exact_board_ram_relaxed_trace_schedule sys' h' tail sysf hf ->
    scalar_exact_board_ram_relaxed_trace_schedule sys h
      ((observation, board_mmio_trace board (macro_bus_trace observation)) :: tail)
      sysf hf.

Theorem scalar_exact_board_ram_outcome_schedule_has_relaxed_trace
    sys h s inputs boundaries observations sysf hf :
  scalar_exact_board_ram_outcome_schedule initial_ram disk sectors
    sys h s inputs boundaries observations sysf hf ->
  scalar_exact_board_ram_relaxed_trace_schedule sys h
    (map (fun observation =>
      (observation, board_mmio_trace board (macro_bus_trace observation))) observations)
    sysf hf.
Proof.
  induction 1 as [sys h s | sys h s i waiting sys1 h1 s1 trace observation
    inputs boundaries observations sysf hf _ Hround _ IH].
  - constructor.
  - cbn [map].
    destruct Hround as [Hsource _ Hclocked _ _].
    econstructor.
    + split.
      * apply direct_macro_has_relaxed_trace. exact Hsource.
      * destruct Hclocked as [[Hsilent _ _] _].
        exact (sail_board_silent_schedule_in_relaxed_board board sys sys1 eq_refl Hsilent).
    + exact IH.
Qed.

End ExactRamRelaxedTrace.
