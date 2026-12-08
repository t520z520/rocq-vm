(** * Transfer a relaxed invariant with device observations to an exact Sail schedule *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness DirectRelaxedBoard
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaMmioTraceReplay ScalarAccessBoardExactPmaSourceLabelledProjection.

Open Scope Z_scope.

Theorem scalar_exact_board_mmio_schedule_safety_from_relaxed_board `{FloatOps}
    (initial_ram : RamState) (disk : gmap Z byte) sectors admissible
    (safe : ST.regstate -> SailPhysicalMemory -> list (HartMacroObservation * list BusTxn) -> Prop) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let reset := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let reset_hart := scalar_board_reset_hart in
  let reset_regs :=
    scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors admissible ->
  (forall sys h regs observations,
    clos_refl_trans SysState (relaxed_sail_board_step board) reset sys ->
    scalar_exact_board_source_labelled_schedule reset reset_hart observations sys h ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h regs ->
    safe regs (memory sys) observations) ->
  forall inputs rounds final mem labels,
    sail_macro_schedule (sail_scalar_physical_effects board) admissible
      reset_regs (memory reset) inputs rounds final mem ->
    sail_schedule_outcomes (sail_scalar_physical_effects board)
      reset_regs (memory reset) inputs rounds labels ->
    exists observations,
      labels = map (fun round => macro_boundary_outcome (fst round)) observations /\
      safe final mem observations.
Proof.
  intros board reset reset_hart reset_regs memory Hmatch Hsafe inputs rounds final mem labels
    Hrun Hlabels.
  destruct (scalar_exact_board_replay_mmio_trace_schedule_from_reset_with_matcher
    initial_ram disk sectors admissible inputs rounds final mem Hmatch Hrun)
    as (sys & h & observations & Htrace & Hrelaxed & Hboundary & Hmem).
  pose proof (scalar_exact_board_mmio_trace_schedule_projects_source initial_ram disk sectors
    reset reset_hart reset_regs inputs rounds observations sys h Htrace) as Hsource.
  pose proof (scalar_exact_board_mmio_trace_schedule_projects_outcomes initial_ram disk sectors
    reset reset_hart reset_regs inputs rounds observations sys h Htrace) as Houtcomes.
  exists observations. split.
  - eapply sail_schedule_outcomes_unique; eassumption.
  - rewrite Hmem. exact (Hsafe sys h final observations Hrelaxed Hsource Hboundary).
Qed.
