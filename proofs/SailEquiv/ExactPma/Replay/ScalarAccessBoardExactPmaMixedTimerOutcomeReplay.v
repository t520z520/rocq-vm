(** * Add typed timer reads and writes to the mixed observed reset replay *)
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
  ScalarAccessBoardExactPmaMixedCompressedOutcomeReplay
  ScalarAccessBoardExactPmaObservedTimerLoad ScalarAccessBoardExactPmaObservedTimerStore.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ExactObservedTimerReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Definition scalar_exact_board_mixed_timer_outcome_admissible i s mem : Prop :=
  scalar_exact_board_mixed_compressed_outcome_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_timer_load_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_mtimecmp0_store_input initial_ram disk sectors i s mem.

Theorem scalar_exact_board_mixed_timer_outcome_matcher :
  scalar_exact_board_actual_macro_matcher initial_ram disk sectors
    scalar_exact_board_mixed_timer_outcome_admissible.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary [Hcovered | [Hload | Hstore]] Hrun.
  - exact (scalar_exact_board_mixed_compressed_outcome_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hboundary Hcovered Hrun).
  - exact (scalar_exact_board_observed_timer_load_input_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hboundary Hload Hrun).
  - exact (scalar_exact_board_observed_mtimecmp0_store_input_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hboundary Hstore Hrun).
Qed.

Theorem scalar_exact_board_replay_mixed_timer_outcomes_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_mixed_timer_outcome_admissible
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf,
    scalar_board_related_sail_replay board boundary sys0 h0 s0 inputs boundaries sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  exact (scalar_exact_board_replay_actual_schedule_from_reset initial_ram disk sectors
    scalar_exact_board_mixed_timer_outcome_admissible inputs boundaries sf memf
    scalar_exact_board_mixed_timer_outcome_matcher Hschedule).
Qed.

End ExactObservedTimerReplay.
