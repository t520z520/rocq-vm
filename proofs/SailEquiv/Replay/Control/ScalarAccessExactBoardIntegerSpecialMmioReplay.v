(** Replay integer and generated control outcomes together with ordered MMIO. *)
From Stdlib Require Import ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus
  SailScalarPhysicalBus MacroSchedule DirectRelaxedBoard ScalarAccessPointerMask
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaMmioTraceReplay ScalarAccessBoardExactPmaMmioRelaxedTrace
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaCertifiedMatcherReplay
  ScalarAccessBoardExactPmaObservedIntegerControlReplay
  ScalarAccessBoardExactPmaGeneratedMscratchModify
  ScalarAccessExactBoardSpecialControlGeneratedReachable
  ScalarAccessExactBoardSpecialControlMmioReplay.

Open Scope Z_scope.

Section IntegerSpecialMmioReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_integer_special_mmio_input
    (mmio : macro_input -> ST.regstate -> SailPhysicalMemory -> Prop) i s mem : Prop :=
  scalar_exact_board_generated_special_generated_only i s mem \/
  (scalar_exact_board_observed_integer_control_input initial_ram disk sectors i s mem \/
   (scalar_exact_board_generated_mscratch_modify_input i s mem \/ mmio i s mem)).

Theorem scalar_exact_board_integer_special_mmio_matcher mmio :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors mmio ->
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (scalar_exact_board_integer_special_mmio_input mmio).
Proof.
  intro Hmmio.
  unfold scalar_exact_board_integer_special_mmio_input.
  apply scalar_exact_board_special_control_or_mmio_matcher.
  apply scalar_exact_board_mmio_trace_matcher_union.
  - apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome.
    apply scalar_exact_board_observed_integer_control_matcher.
  - apply scalar_exact_board_mmio_trace_matcher_union; [|exact Hmmio].
    apply scalar_exact_board_mmio_trace_matcher_from_ram_outcome.
    apply scalar_exact_board_generated_mscratch_modify_ram_outcome_matcher.
Qed.

Theorem scalar_exact_board_replay_integer_special_mmio_from_reset
    mmio inputs boundaries sf memf :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let s0 := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let memory := fun sys => mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors mmio ->
  sail_macro_schedule (sail_scalar_physical_effects board)
    (scalar_exact_board_integer_special_mmio_input mmio)
    s0 (memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_mmio_trace_schedule initial_ram disk sectors sys0
      scalar_board_reset_hart s0 inputs boundaries observations sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    (scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sysf hf sf /\
      scalar_pmm_disabled sf PrivM) /\
    memf = memory sysf.
Proof.
  intros board sys0 s0 memory Hmmio Hschedule.
  eapply scalar_exact_board_replay_mmio_trace_schedule_from_reset_with_matcher.
  - exact (scalar_exact_board_integer_special_mmio_matcher mmio Hmmio).
  - exact Hschedule.
Qed.

Theorem scalar_exact_board_replay_integer_special_mmio_with_relaxed_trace_from_reset
    mmio inputs boundaries sf memf :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let s0 := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let memory := fun sys => mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors mmio ->
  sail_macro_schedule (sail_scalar_physical_effects board)
    (scalar_exact_board_integer_special_mmio_input mmio)
    s0 (memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_mmio_trace_schedule initial_ram disk sectors sys0
      scalar_board_reset_hart s0 inputs boundaries observations sysf hf /\
    scalar_exact_board_mmio_relaxed_trace_schedule sys0
      scalar_board_reset_hart observations sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    (scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sysf hf sf /\
      scalar_pmm_disabled sf PrivM) /\
    memf = memory sysf.
Proof.
  intros board sys0 s0 memory Hmmio Hschedule.
  destruct (scalar_exact_board_replay_integer_special_mmio_from_reset
    mmio inputs boundaries sf memf Hmmio Hschedule)
    as (sysf & hf & observations & Hsteps & Hboard & Hfinal).
  exists sysf, hf, observations. split; [exact Hsteps|].
  split; [|exact (conj Hboard Hfinal)].
  exact (scalar_exact_board_mmio_trace_schedule_has_relaxed_trace
    initial_ram disk sectors sys0 scalar_board_reset_hart s0 inputs boundaries
    observations sysf hf Hsteps).
Qed.

End IntegerSpecialMmioReplay.
