(** * Transfer a checked Sail-to-direct macro match to the relaxed model *)
From Stdlib Require Import List.
From RocqVM.Base Require Import Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import Hart FloatOps Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SeqMacro SeqMacroOutcome BoundaryOutcomeAgreement DirectRelaxedMacro.

Theorem sail_macro_in_relaxed_steps_from_direct_match `{FloatOps} {HB SB}
    (cfg : PlatformConfig) irqs mtime (bus : BusSlaveRel HB)
    (handle : effect_handler_on (ST.regstate * SB))
    (related : HartState -> HB -> ST.regstate -> SB -> Prop)
    step_no exit_wait tick h before s sb label h' after expected_waiting expected expected_bus expected_trace
    waiting actual actual_bus actual_trace :
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h before label h' after ->
  sail_macro_step handle step_no exit_wait tick s sb expected_waiting expected expected_bus expected_trace ->
  sail_macro_observes_hart_outcome handle step_no exit_wait s sb expected_waiting expected_trace
    (macro_boundary_outcome label) ->
  related h' after expected expected_bus ->
  sail_macro_step handle step_no exit_wait tick s sb waiting actual actual_bus actual_trace ->
  paired_steps cfg irqs mtime bus h before (macro_bus_trace label) h' after /\
  related h' after actual actual_bus /\
  sail_macro_observes_hart_outcome handle step_no exit_wait s sb waiting actual_trace
    (macro_boundary_outcome label).
Proof.
  intros Hdirect Hmatched Houtcome Hrelated Hactual.
  destruct (sail_macro_step_deterministic handle step_no exit_wait tick s sb
    expected_waiting expected expected_bus expected_trace waiting actual actual_bus actual_trace Hmatched Hactual)
    as (<- & <- & <- & <-).
  split; [now apply direct_hart_macro_reproduced_by_relaxed_steps|now split].
Qed.
