(** * Derive waiting, interrupts and fetch faults before observed integer coverage *)
From Stdlib Require Import ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule DirectRelaxedBoard
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardRelatedReplay
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaMixedPendingInterruptReplay
  ScalarAccessBoardExactPmaBeforeInstructionReplay ScalarAccessBoardExactPmaMixedCompressedOutcomeReplay
  ScalarAccessBoardExactPmaMixedObservedAluReplay ScalarAccessBoardExactPmaObservedIntegerControlReplay.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section MixedObservedIntegerReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Definition scalar_exact_board_mixed_observed_integer_admissible i s mem : Prop :=
  scalar_exact_board_mixed_observed_alu_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_integer_control_input initial_ram disk sectors i s mem.

Theorem scalar_exact_board_mixed_observed_integer_matcher :
  scalar_exact_board_actual_macro_matcher initial_ram disk sectors
    scalar_exact_board_mixed_observed_integer_admissible.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary [Hcovered | Hinteger] Hrun.
  - exact (scalar_exact_board_mixed_observed_alu_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hboundary Hcovered Hrun).
  - exact (scalar_exact_board_actual_macro_matcher_of_ram_outcomes initial_ram disk sectors
      _ (scalar_exact_board_observed_integer_control_matcher initial_ram disk sectors)
      i sys h s waiting final final_mem trace Hboundary Hinteger Hrun).
Qed.

Definition scalar_exact_board_observed_integer_schedule_input :=
  scalar_exact_board_before_instruction_admissible_for initial_ram disk sectors
    scalar_exact_board_mixed_observed_integer_admissible.

Theorem scalar_exact_board_replay_observed_integer_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_observed_integer_schedule_input
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf,
    scalar_board_related_sail_replay board boundary sys0 h0 s0 inputs boundaries sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  exact (scalar_exact_board_replay_actual_schedule_from_reset initial_ram disk sectors
    scalar_exact_board_observed_integer_schedule_input inputs boundaries sf memf
    (scalar_exact_board_before_instruction_matcher_for initial_ram disk sectors
      scalar_exact_board_mixed_observed_integer_admissible
      scalar_exact_board_mixed_observed_integer_matcher) Hschedule).
Qed.

End MixedObservedIntegerReplay.
