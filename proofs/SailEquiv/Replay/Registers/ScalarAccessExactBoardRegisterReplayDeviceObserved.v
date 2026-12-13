(** * Clocked register replay with the expanded translated device observations *)
From Stdlib Require Import ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule DirectRelaxedBoard ICacheBoundary ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary ScalarAccessBoardMachinePmmLegalize
  ScalarAccessExactBoardRegisterReplaySynchronized ScalarAccessExactBoardRegisterReplayResultTick
  ScalarAccessExactBoardRegisterReplayTranslatedObserved
  ScalarAccessBoardExactPmaTranslatedDeviceStoreAcceptedSourceReplay
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformLoadReplay
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay.

Open Scope Z_scope.

Section ObservedExtensions.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_exact_board_register_device_observed_admissible i s mem :=
  scalar_exact_board_register_translated_observed_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_translated_aligned_sig_platform_load_input initial_ram disk sectors i s mem \/
  scalar_exact_board_translated_device_store_accepted_input initial_ram disk sectors i s mem.

Lemma scalar_exact_board_register_device_observed_matcher :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    scalar_exact_board_register_device_observed_admissible.
Proof.
  unfold scalar_exact_board_register_device_observed_admissible.
  apply scalar_exact_board_source_labelled_matcher_union.
  - apply scalar_exact_board_register_translated_observed_matcher.
  - apply scalar_exact_board_source_labelled_matcher_union.
    + apply scalar_exact_board_translated_aligned_sig_platform_load_source_matcher.
    + apply scalar_exact_board_translated_device_store_accepted_matcher.
Qed.

Theorem scalar_exact_board_synchronized_register_schedule_with_device_observations_and_result_tick_from_reset
    inputs rounds sf mf :
  let sys := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  sail_macro_schedule handle (scalar_exact_board_register_active_exit_result_tick_case
    scalar_exact_board_register_device_observed_admissible) s mem inputs rounds sf mf ->
  exists dst observations,
    scalar_exact_board_synchronized_register_schedule initial_ram disk sectors
      (sys, h) s mem inputs rounds observations dst sf mf.
Proof.
  intros sys h s mem Hrun.
  eapply scalar_exact_board_match_active_exit_register_schedule_with_result_tick.
  - apply scalar_exact_board_register_device_observed_matcher.
  - exact Hrun.
  - split; [|reflexivity].
    split.
    + split; [apply rt_refl|].
      split; [apply icache_byte_matches_ram_empty|].
      apply scalar_exact_board_boundary_from_reset. lia.
    + exact (scalar_exact_board_reset_machine_pmm_disabled 0x80000000).
Qed.
End ObservedExtensions.
