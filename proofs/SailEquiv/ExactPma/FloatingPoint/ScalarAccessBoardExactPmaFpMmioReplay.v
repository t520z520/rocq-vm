(** Combine observed register floating-point rounds with a mixed MMIO matcher. *)
From Stdlib Require Import ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVMProofs.SailEquiv Require Import SailBridge MacroSchedule SailPhysicalBus
  ScalarAccessBoardExactPmaMmioTraceReplay ScalarAccessBoardExactPmaCertifiedMatcherReplay
  ScalarAccessBoardExactPmaFpClassSchedule ScalarAccessBoardExactPmaFpCompareSchedule
  ScalarAccessBoardExactPmaFpMoveToIntSchedule ScalarAccessBoardExactPmaFpRegSchedule
  ScalarAccessExactBoardSpecialControlMmioReplay ScalarAccessExactBoardMemoryAtomicTrapMmioReplay.

Definition scalar_exact_board_fp_or_mmio_input
    (extra : macro_input -> ST.regstate -> SailPhysicalMemory -> Prop) i s mem : Prop :=
  scalar_exact_board_observed_fp_class_input i s mem \/
  scalar_exact_board_observed_sail_fp_compare_input i s mem \/
  scalar_exact_board_observed_fp_move_to_int_input i s mem \/
  scalar_exact_board_observed_fp_reg_input i s mem \/
  extra i s mem.

Theorem scalar_exact_board_fp_or_mmio_matcher
    (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z) extra :
  @scalar_exact_board_mmio_trace_matcher SailFloatOps initial_ram disk sectors extra ->
  @scalar_exact_board_mmio_trace_matcher SailFloatOps initial_ram disk sectors
    (scalar_exact_board_fp_or_mmio_input extra).
Proof.
  intro Hextra.
  unfold scalar_exact_board_fp_or_mmio_input.
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome;
     apply scalar_exact_board_observed_fp_class_outcome_matcher|].
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome;
     apply scalar_exact_board_observed_sail_fp_compare_outcome_matcher|].
  apply scalar_exact_board_mmio_trace_matcher_union;
    [apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome;
     apply scalar_exact_board_observed_fp_move_to_int_outcome_matcher|].
  apply scalar_exact_board_mmio_trace_matcher_union; [|exact Hextra].
  apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome.
  apply scalar_exact_board_observed_fp_reg_outcome_matcher.
Qed.

Corollary scalar_exact_board_fp_memory_atomic_trap_mmio_matcher
    (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z) :
  @scalar_exact_board_mmio_trace_matcher SailFloatOps initial_ram disk sectors
    (scalar_exact_board_fp_or_mmio_input
      (@scalar_exact_board_memory_atomic_trap_mmio_input SailFloatOps initial_ram disk sectors)).
Proof.
  apply scalar_exact_board_fp_or_mmio_matcher.
  apply scalar_exact_board_memory_atomic_trap_mmio_matcher.
Qed.
