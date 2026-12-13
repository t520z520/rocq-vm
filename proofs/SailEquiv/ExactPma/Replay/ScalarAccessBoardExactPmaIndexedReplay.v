(** * Compose exact replay matchers indexed by instruction or device case *)
From Stdlib Require Import ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus MacroSchedule
  ScalarAccessBoardExactPmaMmioTraceReplay ScalarAccessBoardExactPmaSourceLabelledMatcherReplay.

Section IndexedReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).
Context {Case : Type}.
Context (admissible : Case -> macro_input -> ST.regstate -> SailPhysicalMemory -> Prop).

Lemma scalar_exact_board_source_labelled_matcher_indexed :
  (forall case, scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (admissible case)) ->
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (fun i s m => exists case, admissible case i s m).
Proof.
  intros Hcase i sys h s waiting sf memf trace Hboundary [case Hinput] Hrun.
  exact (Hcase case i sys h s waiting sf memf trace Hboundary Hinput Hrun).
Qed.

Lemma scalar_exact_board_mmio_trace_matcher_indexed :
  (forall case, scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (admissible case)) ->
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (fun i s m => exists case, admissible case i s m).
Proof.
  intros Hcase i sys h s waiting sf memf trace Hboundary [case Hinput] Hrun.
  exact (Hcase case i sys h s waiting sf memf trace Hboundary Hinput Hrun).
Qed.
End IndexedReplay.
