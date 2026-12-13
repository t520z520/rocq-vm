(** * Mix automatic WFI outcomes with exact compressed RAM and illegal rounds *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule DirectRelaxedBoard
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardRelatedReplay
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaRawRamOutcomeSchedule
  ScalarAccessBoardExactPmaMixedPendingInterruptReplay ScalarAccessBoardExactPmaBeforeInstructionReplay
  ScalarAccessBoardExactPmaAutomaticWfiOutcomesReplay
  ScalarAccessBoardExactPmaObservedCompressedIllegal ScalarAccessBoardExactPmaCompressedMemorySchedule.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section MixedCompressedOutcomes.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Theorem scalar_exact_board_actual_macro_matcher_of_ram_outcomes admissible :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors admissible ->
  scalar_exact_board_actual_macro_matcher initial_ram disk sectors admissible.
Proof.
  intros Hmatch i sys h s waiting final final_mem trace (Hinvariant & Hpmm) Hadmit Hrun.
  destruct (Hmatch i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun)
    as (sys' & h' & observation & Hmem & [_ _ [[Hsteps _ _] _] Hnext Hcontrols]).
  exists sys', h'. split; [exact Hsteps|]. split; [|exact Hmem].
  exact (conj Hnext (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm)).
Qed.

Definition scalar_exact_board_mixed_compressed_outcome_admissible i s mem : Prop :=
  scalar_exact_board_automatic_wfi_outcomes_schedule_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_ram_and_compressed_memory_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_illegal_input i s mem.

Theorem scalar_exact_board_mixed_compressed_outcome_matcher :
  scalar_exact_board_actual_macro_matcher initial_ram disk sectors
    scalar_exact_board_mixed_compressed_outcome_admissible.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary [Hmixed | [Hram | Hillegal]] Hrun.
  - apply (scalar_exact_board_before_instruction_matcher_for initial_ram disk sectors
      (scalar_exact_board_observed_instruction_or_wfi_trap_admissible initial_ram disk sectors)
      (scalar_exact_board_observed_instruction_or_wfi_trap_matcher initial_ram disk sectors)
      i sys h s waiting final final_mem trace Hboundary); [|exact Hrun].
    now apply scalar_exact_board_automatic_wfi_outcomes_input_is_before_instruction.
  - exact (scalar_exact_board_actual_macro_matcher_of_ram_outcomes
      (scalar_exact_board_observed_ram_and_compressed_memory_admissible initial_ram disk sectors)
      (scalar_exact_board_observed_ram_and_compressed_memory_matcher initial_ram disk sectors)
      i sys h s waiting final final_mem trace Hboundary Hram Hrun).
  - assert (Hframed : scalar_exact_board_raw_ram_outcome_schedule_input initial_ram disk sectors
      i s (board_memory sys)).
    { right. now apply scalar_exact_board_observed_compressed_illegal_is_framed. }
    exact (scalar_exact_board_actual_macro_matcher_of_ram_outcomes
      (scalar_exact_board_raw_ram_outcome_schedule_input initial_ram disk sectors)
      (scalar_exact_board_raw_ram_outcome_schedule_matcher initial_ram disk sectors)
      i sys h s waiting final final_mem trace Hboundary Hframed Hrun).
Qed.

Theorem scalar_exact_board_replay_mixed_compressed_outcomes_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_mixed_compressed_outcome_admissible
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf,
    scalar_board_related_sail_replay board boundary sys0 h0 s0 inputs boundaries sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  exact (scalar_exact_board_replay_actual_schedule_from_reset initial_ram disk sectors
    scalar_exact_board_mixed_compressed_outcome_admissible inputs boundaries sf memf
    scalar_exact_board_mixed_compressed_outcome_matcher Hschedule).
Qed.

End MixedCompressedOutcomes.
