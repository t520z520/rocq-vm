(** * Ordered reset replay of translated CLINT split-load access faults across both fragments *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness DirectRelaxedBoard
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessBoardExactPmaCertifiedMatcherReplay
  ScalarAccessBoardExactPmaClintTranslatedClassifiedFirstLoadRangeObserved
  ScalarAccessBoardExactPmaCompressedClintTranslatedClassifiedFirstLoadRangeObserved
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighFaultObserved
  ScalarAccessBoardExactPmaCompressedClintTranslatedAcceptedFirstLoadHighFaultObserved.

Open Scope Z_scope.

Section TranslatedSplitLoadReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Definition scalar_exact_board_translated_split_clint_load_access_fault_input i s mem : Prop :=
  scalar_exact_board_observed_clint_translated_classified_first_load_range_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_clint_translated_classified_first_load_range_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_translated_accepted_first_load_high_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_clint_translated_accepted_first_load_high_fault_input initial_ram disk sectors i s mem.

Theorem scalar_exact_board_translated_split_clint_load_access_fault_matcher :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    scalar_exact_board_translated_split_clint_load_access_fault_input.
Proof.
  unfold scalar_exact_board_translated_split_clint_load_access_fault_input.
  repeat apply scalar_exact_board_mmio_trace_matcher_union.
  - apply scalar_exact_board_observed_clint_translated_classified_first_load_range_fault_mmio_matcher.
  - apply scalar_exact_board_observed_compressed_clint_translated_classified_first_load_range_fault_mmio_matcher.
  - apply scalar_exact_board_observed_clint_translated_accepted_first_load_high_fault_mmio_matcher.
  - apply scalar_exact_board_observed_compressed_clint_translated_accepted_first_load_high_fault_mmio_matcher.
Qed.

Theorem scalar_exact_board_replay_translated_split_clint_load_access_fault_from_reset
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle
    (fun i s mem => scalar_pmp_slot16_not_tor_locked s ->
      scalar_exact_board_translated_split_clint_load_access_fault_input i s mem /\
      scalar_pmp_slot16_round_safe 0x80000000 i s mem)
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_mmio_trace_schedule initial_ram disk sectors sys0 h0 s0
      inputs boundaries observations sysf hf /\
    sail_schedule_outcomes handle s0 (board_memory sys0) inputs boundaries
      (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) boundaries /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  exact (scalar_exact_board_replay_mmio_from_reset_with_certified_matcher
    initial_ram disk sectors scalar_exact_board_translated_split_clint_load_access_fault_input
    inputs boundaries sf memf scalar_exact_board_translated_split_clint_load_access_fault_matcher).
Qed.

End TranslatedSplitLoadReplay.
