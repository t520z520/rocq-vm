(** * Any exact RAM replay of the same Sail schedule has the same outcome labels *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailMacro
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule SeqMacroOutcome BoundaryOutcomeAgreement
  ScalarAccessBoardExactPmaRamOutcomeSchedule.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ExactRamOutcomeLabels.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition replay := scalar_exact_board_ram_outcome_schedule initial_ram disk sectors.
Local Definition round := scalar_exact_board_ram_outcome_round initial_ram disk sectors.

Theorem scalar_exact_board_ram_outcome_round_label_unique i sys h other other_h s waiting
    sys1 h1 other1 other_h1 s1 trace observation other_observation :
  board_memory sys = board_memory other ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting s1 (board_memory sys1) trace ->
  round i sys h s waiting sys1 h1 s1 trace observation ->
  round i other other_h s waiting other1 other_h1 s1 trace other_observation ->
  macro_boundary_outcome observation = macro_boundary_outcome other_observation.
Proof.
  intros Hmemory Hrun [_ Hobserved _ _ _] [_ Hother _ _ _].
  change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
    s (board_memory other) waiting trace (macro_boundary_outcome other_observation)) in Hother.
  rewrite <- Hmemory in Hother.
  exact (sail_macro_hart_outcome_unique handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting s1 (board_memory sys1) trace
    (macro_boundary_outcome observation) (macro_boundary_outcome other_observation)
    Hrun Hobserved Hother).
Qed.

Theorem scalar_exact_board_ram_outcome_schedule_labels_unique
    sys h other other_h s inputs boundaries observations other_observations sysf hf otherf other_hf :
  board_memory sys = board_memory other ->
  replay sys h s inputs boundaries observations sysf hf ->
  replay other other_h s inputs boundaries other_observations otherf other_hf ->
  map macro_boundary_outcome observations = map macro_boundary_outcome other_observations.
Proof.
  intros Hmemory Hfirst. revert other other_h other_observations otherf other_hf Hmemory.
  induction Hfirst as [sys h s | sys h s i waiting sys1 h1 s1 trace observation
      inputs boundaries observations sysf hf Hrun Hround Hrest IH];
    intros other other_h other_observations otherf other_hf Hmemory Hsecond.
  - now inversion Hsecond.
  - inversion Hsecond as [| other0 other_h0 other_s0 other_i other_wait
      other1 other_h1 other_s1 other_trace other_observation other_inputs other_boundaries
      other_tail otherf0 other_hf0 Hother_run Hother_round Hother_rest]; subst.
    cbn [map]. f_equal.
    + eapply scalar_exact_board_ram_outcome_round_label_unique; eassumption.
    + eapply IH with (other := other1); [unfold board_memory in *; congruence|exact Hother_rest].
Qed.

End ExactRamOutcomeLabels.
