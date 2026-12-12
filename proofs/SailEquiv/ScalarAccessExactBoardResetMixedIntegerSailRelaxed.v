(** From-reset mixed-integer source certificates yield a generated Sail
    schedule, and every Sail execution over the same inputs replays in the
    exact-board relaxed trace. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  MacroSchedule SailPhysicalBus SailScalarPhysicalBus
  BoardMmioTrace SeqMacroOutcome
  ScalarAccessBoardExactPma ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaRamOutcomeScheduleAppend
  ScalarAccessBoardExactPmaRamOutcomeSailSchedule
  ScalarAccessBoardExactPmaRamOutcomeRelaxedTrace
  ScalarAccessBoardExactPmaRamOutcomeSailRelaxed
  ScalarAccessExactBoardMixedIntegerRamCertificateFromGlobalBound
  ScalarAccessExactBoardResetMixedIntegerRamScheduleClosed.

Open Scope Z_scope.

Local Notation reset_board := (sail_rva20s64_board_config 0x80000000).
Local Notation reset_sys := (scalar_board_reset_sys 0x80000000).
Local Notation reset_sail_state :=
  (scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000)).

Theorem scalar_exact_board_reset_mixed_integer_sail_relaxed
    `{FloatOps} ram disk sectors steps :
  mixed_integer_source_encoding_certificate ram
    (hart_pc scalar_board_reset_hart) steps ->
  bv_unsigned (hart_pc scalar_board_reset_hart) +
    mixed_integer_byte_length steps <= 0x100000000 ->
  exists inputs boundaries observations sysf hf sf,
    scalar_exact_board_ram_outcome_schedule ram disk sectors
      (reset_sys ram disk sectors) scalar_board_reset_hart reset_sail_state
      inputs boundaries observations sysf hf /\
    length observations = length steps /\
    scalar_ram_outcome_last_state reset_sail_state boundaries = sf /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sysf hf sf /\
    mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf) =
      mkSailPhysicalMemory
        (sys_rom (reset_sys ram disk sectors))
        (sys_ram (reset_sys ram disk sectors)) /\
    sail_macro_schedule (sail_scalar_physical_effects
      reset_board)
      (fun _ _ _ => True) reset_sail_state
      (mkSailPhysicalMemory (sys_rom (reset_sys ram disk sectors))
        (sys_ram (reset_sys ram disk sectors)))
      inputs boundaries sf (mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf)) /\
    (forall admissible sail_boundaries sailf memf,
      sail_macro_schedule (sail_scalar_physical_effects
        reset_board) admissible reset_sail_state
        (mkSailPhysicalMemory (sys_rom (reset_sys ram disk sectors))
          (sys_ram (reset_sys ram disk sectors)))
        inputs sail_boundaries sailf memf ->
      sail_boundaries = boundaries /\
      sailf = sf /\
      memf = mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf) /\
      scalar_exact_board_ram_relaxed_trace_schedule
        (reset_sys ram disk sectors) scalar_board_reset_hart
        (map (fun observation =>
          (observation, board_mmio_trace
            reset_board
            (macro_bus_trace observation))) observations)
        sysf hf).
Proof.
  intros Hencoded Hbound.
  destruct (scalar_exact_board_reset_mixed_integer_ram_schedule_from_encoding
    ram disk sectors steps Hencoded Hbound)
    as (inputs & boundaries & observations & sysf & hf & sf & Htyped & Hlength &
        Hlast & Hfinal & Hmemory).
  subst sf.
  exists inputs, boundaries, observations, sysf, hf,
    (scalar_ram_outcome_last_state reset_sail_state boundaries).
  split; [exact Htyped|].
  split; [exact Hlength|].
  split; [reflexivity|].
  split; [exact Hfinal|].
  split; [exact Hmemory|].
  split.
  - exact (scalar_exact_board_ram_outcome_schedule_has_sail_schedule
      ram disk sectors (reset_sys ram disk sectors) scalar_board_reset_hart
      reset_sail_state inputs boundaries observations sysf hf Htyped).
  - intros admissible sail_boundaries sailf memf Hsail.
    destruct (scalar_exact_board_certified_sail_schedule_has_relaxed_trace
      ram disk sectors (reset_sys ram disk sectors) scalar_board_reset_hart
      reset_sail_state inputs boundaries observations sysf hf
      admissible sail_boundaries sailf memf Htyped Hsail)
      as (Hboundaries & Hstate & Hmem & Hrelaxed).
    exact (conj Hboundaries (conj Hstate (conj Hmem Hrelaxed))).
Qed.
