(** * Actual raw integer source matcher for a cross-page two-fragment RAM store *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus ClockBridge MemComposition ScalarAccessGeometry
  MacroSchedule
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaTwoFragmentRamStoreRoundWithControls ScalarAccessBoardControls
  BoundaryOutcomeAgreement SeqMacroOutcome ScalarAccessBoardMachinePmmFramedChain.

Import ListNotations.
Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary initial_ram disk sectors :=
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Definition scalar_exact_board_source_raw_integer_two_fragment_ram_store_input
    initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_two_fragment_ram_store_admissible initial_ram disk sectors i s mem.

Theorem scalar_exact_board_source_raw_integer_two_fragment_ram_store_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  boundary initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_two_fragment_ram_store_admissible initial_ram disk sectors i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    boundary initial_ram disk sectors sys' h' final /\
    scalar_exact_board_source_labelled_round sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros Hmachine Hexit Htick Hadmiss Hrun.
  destruct Hmachine as (Hrelated & HpmmM).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_two_fragment_ram_store_round initial_ram disk sectors i sys h s
    Hrelated Hadmiss)
    as (sys' & h' & canonical & trace' & Hschedule & Hcanonical & Hrelated' & Hcontrols &
      obs & Hsource_round & Hcanonical_outcome).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hcanonical)
    as (Hwaiting & Hfinal & Hmem & Htrace).
  subst waiting final final_mem trace.
  exists sys', h', obs. split; [reflexivity|].
  split.
  - split.
    + exact Hrelated'.
    + exact (scalar_board_machine_pmm_disabled_of_controls s canonical Hcontrols HpmmM).
  - split; [exact Hsource_round|].
    rewrite Hexit.
    change (sail_macro_observes_hart_outcome
      ScalarAccessBoardExactPmaTwoFragmentRamStoreRoundWithControls.handle
      (input_step_no i) false s
      (ScalarAccessBoardExactPmaTwoFragmentRamStoreRoundWithControls.board_memory sys)
      false trace' (macro_boundary_outcome obs)).
    exact Hcanonical_outcome.
Qed.

Theorem scalar_exact_board_source_raw_integer_two_fragment_ram_store_matcher
    initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    (scalar_exact_board_source_raw_integer_two_fragment_ram_store_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmiss) Hrun.
  eapply scalar_exact_board_source_raw_integer_two_fragment_ram_store_step;
    [exact Hmachine|exact Hexit|exact Htick| |exact Hrun].
  apply Hadmiss with (sys := sys) (h := h).
  - exact (proj1 Hmachine).
  - reflexivity.
Qed.
