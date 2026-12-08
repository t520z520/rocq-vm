(** * Replay WFI entry and idle on a closed reset RAM image *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  SeqMacroOutcome ScheduledOutcomeUniqueness DirectRelaxedBoard SailBoardInputs ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaWfiStart
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaMmioTraceReplay ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessExactBoardResetWfiReplay.
From stdpp Require Import gmap.

Import ListNotations.
Open Scope Z_scope.

Corollary scalar_exact_board_replay_reset_wfi_image `{FloatOps} :
  let ram := scalar_exact_board_reset_wfi_image in
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys0 := scalar_board_reset_sys 0x80000000 ram ∅ 0 in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys0) (sys_ram sys0) in
  exists inputs rounds sf sysf hf observations,
    scalar_exact_board_mmio_trace_schedule ram ∅ 0 sys0 scalar_board_reset_hart s0
      inputs rounds observations sysf hf /\
    sail_schedule_outcomes (sail_scalar_physical_effects board) s0 mem inputs rounds
      [HWfiEntered; HWfiIdle] /\
    map (fun round => macro_boundary_outcome (fst round)) observations = [HWfiEntered; HWfiIdle] /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    scalar_exact_board_machine_pmm_boundary ram ∅ 0 sysf hf sf /\
    mem = mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf) /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  apply scalar_exact_board_replay_concrete_reset_wfi.
  exact scalar_exact_board_reset_wfi_image_word.
Qed.
