(** * Add exact base ALU retirement and first-denied PMP LOAD to mixed replay *)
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
  ScalarAccessBoardExactPmaMixedTimerOutcomeReplay
  ScalarAccessBoardExactPmaRawBareMisalignedLoadPmpSchedule
  ScalarAccessBoardExactPmaBaseAluSchedule.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ExactObservedAluReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Definition scalar_exact_board_mixed_observed_alu_admissible i s mem : Prop :=
  scalar_exact_board_mixed_timer_outcome_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_ram_compressed_memory_and_bare_misaligned_load_pmp_input
    initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_base_alu_input i s mem.

Theorem scalar_exact_board_mixed_observed_alu_matcher :
  scalar_exact_board_actual_macro_matcher initial_ram disk sectors
    scalar_exact_board_mixed_observed_alu_admissible.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary [Hcovered | [Hram | Halu]] Hrun.
  - exact (scalar_exact_board_mixed_timer_outcome_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hboundary Hcovered Hrun).
  - exact (scalar_exact_board_actual_macro_matcher_of_ram_outcomes initial_ram disk sectors
      _ (scalar_exact_board_observed_ram_compressed_memory_and_bare_misaligned_load_pmp_matcher
        initial_ram disk sectors)
      i sys h s waiting final final_mem trace Hboundary Hram Hrun).
  - exact (scalar_exact_board_actual_macro_matcher_of_ram_outcomes initial_ram disk sectors
      _ (scalar_exact_board_observed_base_alu_outcome_matcher initial_ram disk sectors)
      i sys h s waiting final final_mem trace Hboundary Halu Hrun).
Qed.

Theorem scalar_exact_board_replay_mixed_observed_alu_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_mixed_observed_alu_admissible
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf,
    scalar_board_related_sail_replay board boundary sys0 h0 s0 inputs boundaries sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  exact (scalar_exact_board_replay_actual_schedule_from_reset initial_ram disk sectors
    scalar_exact_board_mixed_observed_alu_admissible inputs boundaries sf memf
    scalar_exact_board_mixed_observed_alu_matcher Hschedule).
Qed.

End ExactObservedAluReplay.
