(** Continue an admitted RAM schedule after a checked cold-reset round. *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Operators_mwords.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailMacro SailRunDeterminism SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScalarAccessBoardExactPma ScalarAccessBoardInitialBare
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardMachinePmmLegalize ScalarAccessPointerMask
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockSchedule.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_replay_after_reset_ram_round
    `{FloatOps} ram disk sectors admissible first observation trace sys1 h1
    inputs boundaries sf memf :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let i := {| input_irqs := derive_irqs board sys 0;
    input_mtime := clint_mtime (sys_clint sys); input_step_no := 0;
    input_exit_wait := false; input_tick := fun _ => true |} in
  sail_macro_step handle 0 false (fun _ => true)
    s (memory sys) false first (memory sys) trace ->
  scalar_exact_board_ram_outcome_round ram disk sectors i sys h s false sys1 h1
    first trace observation ->
  scalar_exact_board_ram_outcome_matcher ram disk sectors admissible ->
  sail_macro_schedule handle admissible first (memory sys) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_ram_outcome_schedule ram disk sectors sys h s
      (i :: inputs) ((false, first, memory sys1, trace) :: boundaries)
      (observation :: observations) sysf hf /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sysf hf sf /\
    scalar_pmm_disabled sf PrivM /\ memf = memory sysf.
Proof.
  intros sys h s i Hrun Hround Hmatch Hsuffix.
  pose proof Hround as [Hlabelled Hobs Hclock Hinvariant Hcontrols].
  pose proof Hclock as Hclock_shape.
  destruct Hclock_shape as [Hexecution Hcounter].
  destruct Hexecution as [Hsilent [w [tr Hrun']] Hstate].
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hrun')
    as (_ & _ & Hmem & _).
  assert (Hpmm : scalar_pmm_disabled first PrivM).
  { eapply scalar_board_machine_pmm_disabled_of_controls; [exact Hcontrols|].
    exact (scalar_exact_board_reset_machine_pmm_disabled 0x80000000). }
  destruct (scalar_exact_board_replay_ram_outcome_schedule ram disk sectors admissible
    first (memory sys) inputs boundaries sf memf Hmatch Hsuffix sys1 h1 Hmem Hinvariant Hpmm)
    as (sysf & hf & observations & Htail & Hfinal).
  exists sysf, hf, observations.
  split; [|exact Hfinal].
  eapply ScalarRamOutcomeScheduleNext; [| |exact Htail].
  - change (sail_macro_step handle 0 false (fun _ => true)
      s (memory sys) false first (memory sys1) trace).
    change (memory sys = memory sys1) in Hmem.
    rewrite <- Hmem. exact Hrun.
  - exact Hround.
Qed.
