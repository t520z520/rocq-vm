(** * Synchronized cold-boot schedules with translated split loads across all widths *)
From Stdlib Require Import ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule DirectRelaxedBoard ICacheBoundary ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary ScalarAccessBoardMachinePmmLegalize
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardExactPmaObservedFenceIFields
  ScalarAccessExactBoardRegisterInput ScalarAccessExactBoardRegisterReplaySynchronized
  ScalarAccessExactBoardRegisterReplayTranslatedReset
  ScalarAccessBoardExactPmaTranslatedAnyWidthSplitReadReplay.

Open Scope Z_scope.

Section AnyWidthSplitReadReset.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_exact_board_register_any_width_split_read_admissible i s mem :=
  scalar_exact_board_register_translated_reset_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_translated_any_width_split_read_input initial_ram disk sectors i s mem.

Definition scalar_exact_board_register_any_width_split_read_replay_case i s mem :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  scalar_exact_board_register_any_width_split_read_admissible
    (scalar_exact_board_register_input s (input_step_no i)) s mem.

Lemma scalar_exact_board_register_any_width_split_read_matcher :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    scalar_exact_board_register_any_width_split_read_admissible.
Proof.
  unfold scalar_exact_board_register_any_width_split_read_admissible.
  apply scalar_exact_board_source_labelled_matcher_union.
  - apply scalar_exact_board_register_translated_reset_matcher.
  - apply scalar_exact_board_translated_any_width_split_read_source_matcher.
Qed.

Theorem scalar_exact_board_synchronized_register_schedule_with_any_width_split_reads_from_reset
    inputs rounds sf mf :
  let sys := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  sail_macro_schedule handle scalar_exact_board_register_any_width_split_read_replay_case
    s mem inputs rounds sf mf ->
  exists dst observations,
    scalar_exact_board_synchronized_register_schedule initial_ram disk sectors
      (sys, h) s mem inputs rounds observations dst sf mf.
Proof.
  intros sys h s mem Hrun.
  eapply scalar_exact_board_match_synchronized_register_schedule.
  - apply scalar_exact_board_register_any_width_split_read_matcher.
  - exact Hrun.
  - split; [|reflexivity].
    split.
    + split; [apply rt_refl|].
      split; [apply icache_byte_matches_ram_empty|].
      apply scalar_exact_board_boundary_from_reset. lia.
    + exact (scalar_exact_board_reset_machine_pmm_disabled 0x80000000).
Qed.
End AnyWidthSplitReadReset.
