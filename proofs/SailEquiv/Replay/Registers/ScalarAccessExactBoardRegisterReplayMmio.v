(** * Register-sampled exact and relaxed replay with the labelled MMIO cases *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness MacroScheduleTwoWayReplay DirectRelaxedBoard
  ScalarAccessBoardExactPmaClockedSourceSchedule ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaObservedFenceMasks ScalarAccessExactBoardClockedCoveredReplay
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreSplitPmpFaultReplay
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreNativePmpFaultReplay
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreNonstandardFaultReplay
  ScalarAccessExactBoardRegisterReplay
  ScalarAccessExactBoardRegisterInput ScalarAccessExactBoardRelaxedTraceReplay
  ScalarAccessExactBoardClockedRelaxedReplay.

Open Scope Z_scope.

Section RegisterReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).
Definition scalar_exact_board_register_mmio_admissible i s mem :=
  scalar_exact_board_covered_clocked_case initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_fence_masks_input i s mem \/
  scalar_exact_board_translated_ram_low_sig_high_store_split_pmp_fault_input
    initial_ram disk sectors i s mem \/
  scalar_exact_board_translated_ram_low_sig_high_store_native_pmp_fault_input
    initial_ram disk sectors i s mem \/
  scalar_exact_board_translated_ram_low_sig_high_store_nonstandard_fault_input
    initial_ram disk sectors i s mem.

Definition scalar_exact_board_register_mmio_replay_case i s mem :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  scalar_exact_board_register_mmio_admissible
    (scalar_exact_board_register_input s (input_step_no i)) s mem.

Lemma scalar_exact_board_register_mmio_matcher :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    scalar_exact_board_register_mmio_admissible.
Proof.
  apply scalar_exact_board_source_labelled_matcher_union.
  - apply scalar_exact_board_covered_clocked_matcher.
  - apply scalar_exact_board_source_labelled_matcher_union.
    + apply scalar_exact_board_observed_fence_masks_source_matcher.
    + apply scalar_exact_board_source_labelled_matcher_union.
      * apply scalar_exact_board_translated_ram_low_sig_high_store_split_pmp_fault_source_matcher.
      * apply scalar_exact_board_source_labelled_matcher_union.
        -- apply scalar_exact_board_translated_ram_low_sig_high_store_native_pmp_fault_source_matcher.
        -- apply scalar_exact_board_translated_ram_low_sig_high_store_nonstandard_fault_source_matcher.
Qed.

Theorem scalar_exact_board_schedule_replays_register_inputs_with_mmio
    s mem inputs rounds sf mf sys h :
  sail_macro_schedule handle scalar_exact_board_register_mmio_replay_case s mem inputs rounds sf mf ->
  boundary (sys, h) s mem ->
  exists canonical sysf hf observations,
    let labels := map (fun round => macro_boundary_outcome (fst round)) observations in
    Forall2 scalar_board_run_inputs_agree canonical inputs /\
    scalar_exact_board_relaxed_trace_schedule sys h observations sysf hf /\
    source_outcome_schedule scalar_exact_board_clocked_source_step (sys, h)
      canonical labels (sysf, hf) /\
    sail_schedule_outcomes handle s mem inputs rounds labels /\
    boundary (sysf, hf) sf mf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf.
Proof.
  apply scalar_exact_board_schedule_replays_register_inputs.
  apply scalar_exact_board_register_mmio_matcher.
Qed.
End RegisterReplay.
