(** * Replay raw-covered RAM schedules allowing coherent store overlap *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  ScalarAccessPointerMask ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaObservedRamSchedule
  ScalarAccessBoardExactPmaReachableStoreReflect ScalarAccessBoardExactPmaKnownRamRound
  ScalarAccessBoardExactPmaRawKnownRamRound.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section RawCompatibleRamSchedules.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_raw_compatible_ram_schedule_input i s mem : Prop :=
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    scalar_exact_board_raw_known_ram_round_covered_with_cache_policy
      scalar_exact_board_ram_store_icache_compatible i sys h s waiting trace.

Theorem scalar_exact_board_raw_compatible_ram_schedule_is_covered s mem inputs boundaries sf memf :
  sail_macro_schedule handle scalar_exact_board_raw_compatible_ram_schedule_input
    s mem inputs boundaries sf memf ->
  sail_macro_schedule handle
    (scalar_exact_board_observed_ram_schedule_input_with_cache_policy initial_ram disk sectors
      scalar_exact_board_ram_store_icache_compatible)
    s mem inputs boundaries sf memf.
Proof.
  induction 1 as [s mem | s mem i waiting s1 mem1 trace inputs boundaries sf memf
    Hraw Hrun Htail IH].
  - constructor.
  - econstructor; [|exact Hrun|exact IH].
    intros sys h observed final final_mem tr Hmem Hinvariant Hactual.
    apply (scalar_exact_board_covered_ram_round_from_source_fetch_with_cache_policy
      scalar_exact_board_ram_store_icache_compatible initial_ram disk sectors
      i sys h s observed tr Hinvariant).
    apply scalar_exact_board_known_ram_round_covered_from_raw_with_cache_policy.
    exact (Hraw sys h observed final final_mem tr Hmem Hinvariant Hactual).
Qed.

Corollary scalar_exact_board_replay_raw_compatible_ram_schedule_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_raw_compatible_ram_schedule_input
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf,
    scalar_exact_board_realizes_observed_ram_schedule initial_ram disk sectors
      sys0 h0 s0 inputs boundaries sysf hf /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sysf hf sf /\
    scalar_pmm_disabled sf PrivM /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  apply (scalar_exact_board_replay_observed_ram_schedule_from_reset_with_cache_policy
    initial_ram disk sectors scalar_exact_board_ram_store_icache_compatible inputs boundaries sf memf
    scalar_exact_board_ram_store_icache_compatible_sound).
  exact (scalar_exact_board_raw_compatible_ram_schedule_is_covered
    s0 (board_memory sys0) inputs boundaries sf memf Hschedule).
Qed.
End RawCompatibleRamSchedules.
