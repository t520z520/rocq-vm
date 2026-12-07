(** * Replay mixed ordinary RAM retirements and observed LOAD/STORE traps from reset *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule ScalarAccessPointerMask ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaRawRamOutcomeSchedule ScalarAccessBoardExactPmaRawPagedLoadTrapOutcomeSchedule
  ScalarAccessBoardExactPmaRawSplitStoreProtectionOutcomeSchedule DirectRelaxedBoard.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section DataTrapSchedule.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_ram_outcome_schedule_with_data_trap_input i s mem : Prop :=
  scalar_exact_board_ram_outcome_schedule_with_split_store_protection_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_paged_load_trap_input initial_ram disk sectors i s mem.

Theorem scalar_exact_board_ram_outcome_schedule_with_data_trap_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_ram_outcome_schedule_with_data_trap_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm [Hstore | Hload] Hrun.
  - exact (scalar_exact_board_ram_outcome_schedule_with_split_store_protection_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hstore Hrun).
  - apply (scalar_exact_board_ram_outcome_schedule_with_paged_load_trap_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm); [|exact Hrun].
    now right.
Qed.

Theorem scalar_exact_board_replay_ram_outcome_schedule_with_data_trap_from_reset
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_ram_outcome_schedule_with_data_trap_input
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_ram_outcome_schedule initial_ram disk sectors sys0 h0 s0
      inputs boundaries observations sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ scalar_pmm_disabled sf PrivM /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  destruct (scalar_exact_board_replay_ram_outcome_schedule_from_reset initial_ram disk sectors
    scalar_exact_board_ram_outcome_schedule_with_data_trap_input inputs boundaries sf memf
    scalar_exact_board_ram_outcome_schedule_with_data_trap_matcher Hschedule)
    as (sysf & hf & observations & Hrounds & Hboundary & Hpmm & Hmemory).
  exists sysf, hf, observations. split; [exact Hrounds|]. split.
  - exact (scalar_exact_board_ram_outcome_schedule_is_relaxed initial_ram disk sectors
      sys0 h0 s0 inputs boundaries observations sysf hf Hrounds).
  - exact (conj Hboundary (conj Hpmm Hmemory)).
Qed.
End DataTrapSchedule.
