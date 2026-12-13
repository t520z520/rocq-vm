(** * Add asynchronous observations to mixed exact-board reset replay *)
From Stdlib Require Import ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule DirectRelaxedBoard
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardRelatedReplay
  ScalarAccessBoardMachinePmmLegalize ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaMixedPendingInterruptReplay
  ScalarAccessBoardExactPmaReflectObservedInterrupt.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ExactBoardObservedInterrupt.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Definition scalar_exact_board_mixed_observed_interrupt_admissible i s mem : Prop :=
  scalar_exact_board_mixed_waiting_interrupt_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_asynchronous_interrupt_input initial_ram disk sectors i s mem.

Lemma scalar_exact_board_mixed_observed_interrupt_implies_waiting_interrupt i s mem :
  scalar_exact_board_mixed_observed_interrupt_admissible i s mem ->
  scalar_exact_board_mixed_waiting_interrupt_admissible initial_ram disk sectors i s mem.
Proof.
  intros [Hcovered | Hobserved]; [exact Hcovered|].
  right. now apply scalar_exact_board_asynchronous_interrupt_implies_pending_input.
Qed.

Theorem scalar_exact_board_mixed_observed_interrupt_matcher :
  scalar_exact_board_actual_macro_matcher initial_ram disk sectors
    scalar_exact_board_mixed_observed_interrupt_admissible.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hadmit Hrun.
  exact (scalar_exact_board_mixed_waiting_interrupt_matcher initial_ram disk sectors
    i sys h s waiting final final_mem trace Hboundary
    (scalar_exact_board_mixed_observed_interrupt_implies_waiting_interrupt _ _ _ Hadmit)
    Hrun).
Qed.

Theorem scalar_exact_board_replay_mixed_observed_interrupt_schedule_from_reset
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_mixed_observed_interrupt_admissible
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf,
    scalar_board_related_sail_replay board boundary sys0 h0 s0 inputs boundaries sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  exact (scalar_exact_board_replay_actual_schedule_from_reset initial_ram disk sectors
    scalar_exact_board_mixed_observed_interrupt_admissible inputs boundaries sf memf
    scalar_exact_board_mixed_observed_interrupt_matcher Hschedule).
Qed.

End ExactBoardObservedInterrupt.
