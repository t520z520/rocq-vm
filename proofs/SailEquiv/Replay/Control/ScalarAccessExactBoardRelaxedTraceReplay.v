(** * Preserve each source transaction trace in the relaxed replay *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import CLINT Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacro SeqMacroOutcome DirectRelaxedBoard
  DirectRelaxedMacro BoardMmioTrace ScalarAccessBoardExactPmaSourceLabelledProjection.

Import ListNotations.
Open Scope Z_scope.

Section RelaxedTraceReplay.
Context `{FloatOps}.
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

Definition scalar_exact_board_relaxed_trace_round sys h observation sys' h' : Prop :=
  let irqs := derive_irqs board sys 0 in
  let now := clint_mtime (sys_clint sys) in
  (relaxed_macro_trace irqs now (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    h (sys_ram sys) observation h' (sys_ram sys') \/
   exists after_bus, relaxed_macro_trace irqs now (bus_route_step board (MasterHart 0))
     h sys observation h' after_bus) /\
  clos_refl_trans SysState (relaxed_sail_board_step board) sys sys'.

Lemma scalar_exact_board_source_round_has_relaxed_trace sys h observation sys' h' :
  scalar_exact_board_source_labelled_round sys h observation sys' h' ->
  scalar_exact_board_relaxed_trace_round sys h observation sys' h'.
Proof.
  intros (Hmacro & Hsteps). split.
  - destruct Hmacro as [Hram | [after_bus Hbus]].
    + left. now apply direct_macro_has_relaxed_trace.
    + right. exists after_bus. now apply direct_macro_has_relaxed_trace.
  - exact (sail_board_silent_schedule_in_relaxed_board board sys sys' eq_refl Hsteps).
Qed.

Inductive scalar_exact_board_relaxed_trace_schedule :
    SysState -> HartState -> list (HartMacroObservation * list BusTxn) -> SysState -> HartState -> Prop :=
| ScalarRelaxedTraceDone sys h : scalar_exact_board_relaxed_trace_schedule sys h [] sys h
| ScalarRelaxedTraceNext sys h obs middle hm tail sysf hf :
    scalar_exact_board_relaxed_trace_round sys h obs middle hm ->
    scalar_exact_board_relaxed_trace_schedule middle hm tail sysf hf ->
    scalar_exact_board_relaxed_trace_schedule sys h
      ((obs, board_mmio_trace board (macro_bus_trace obs)) :: tail) sysf hf.

Theorem scalar_exact_board_source_schedule_has_relaxed_trace sys h observations sysf hf :
  scalar_exact_board_source_labelled_schedule sys h observations sysf hf ->
  scalar_exact_board_relaxed_trace_schedule sys h observations sysf hf.
Proof.
  induction 1 as [sys h | sys h observation middle hm tail sysf hf Hround Htail IH].
  - constructor.
  - econstructor; [exact (scalar_exact_board_source_round_has_relaxed_trace _ _ _ _ _ Hround)|exact IH].
Qed.
End RelaxedTraceReplay.
