(** * Replay raw ordinary retirements interleaved with framed RAM traps *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule SeqMacroOutcome
  ScalarAccessPointerMask ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaReachableStoreReflect
  ScalarAccessBoardExactPmaKnownRamRound ScalarAccessBoardExactPmaRawKnownRamRound
  ScalarAccessBoardExactPmaRawCompatibleRamSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaRamOutcomeAdapters.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section RawOutcomes.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_framed_ram_trap_input i s mem : Prop :=
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    scalar_pmm_disabled s PrivM ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists sys' h' cause address txns,
      final_mem = board_memory sys' /\
      scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s
        waiting sys' h' final trace (mkHartMacroObservation (HTrap false cause address) txns).

Definition scalar_exact_board_raw_ram_outcome_schedule_input i s mem : Prop :=
  scalar_exact_board_raw_compatible_ram_schedule_input initial_ram disk sectors i s mem \/
  scalar_exact_board_framed_ram_trap_input i s mem.

Theorem scalar_exact_board_raw_ram_outcome_schedule_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_raw_ram_outcome_schedule_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm [Hraw|Htrap] Hrun.
  - pose proof (Hraw sys h waiting final final_mem trace eq_refl Hinvariant Hrun) as Hraw_round.
    pose proof (scalar_exact_board_known_ram_round_covered_from_raw_with_cache_policy
      scalar_exact_board_ram_store_icache_compatible i sys h s waiting trace Hraw_round)
      as Hknown.
    pose proof (scalar_exact_board_covered_ram_round_from_source_fetch_with_cache_policy
      scalar_exact_board_ram_store_icache_compatible initial_ram disk sectors i sys h s waiting trace
      Hinvariant Hknown) as Hobserved.
    destruct (scalar_exact_board_covered_retirement_outcome_round
      scalar_exact_board_ram_store_icache_compatible initial_ram disk sectors i sys h s waiting
      final final_mem trace scalar_exact_board_ram_store_icache_compatible_sound
      Hinvariant Hpmm Hobserved Hrun) as (sys' & h' & txns & Hmem & Hround).
    exists sys', h', (mkHartMacroObservation HRetired txns).
    exact (conj Hmem Hround).
  - destruct (Htrap sys h waiting final final_mem trace eq_refl Hinvariant Hpmm Hrun)
      as (sys' & h' & cause & address & txns & Hmem & Hround).
    exists sys', h', (mkHartMacroObservation (HTrap false cause address) txns).
    exact (conj Hmem Hround).
Qed.

Theorem scalar_exact_board_replay_raw_ram_outcome_schedule_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_raw_ram_outcome_schedule_input
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_ram_outcome_schedule initial_ram disk sectors sys0 h0 s0
      inputs boundaries observations sysf hf /\
    boundary sysf hf sf /\ scalar_pmm_disabled sf PrivM /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  exact (scalar_exact_board_replay_ram_outcome_schedule_from_reset initial_ram disk sectors
    scalar_exact_board_raw_ram_outcome_schedule_input inputs boundaries sf memf
    scalar_exact_board_raw_ram_outcome_schedule_matcher Hschedule).
Qed.
End RawOutcomes.
