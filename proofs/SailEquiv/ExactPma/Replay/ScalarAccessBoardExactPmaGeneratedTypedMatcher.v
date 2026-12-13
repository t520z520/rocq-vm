(** Generic exact-outcome matcher constructors.  The first admission tag
    carries a generated Sail macro and its typed round at every related
    source boundary; determinism aligns it with any actual macro run.  The
    second tag is the existing observed-RAM coverage condition. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro.
From RocqVMProofs.SailEquiv Require Import SailRunDeterminism SailPhysicalBus SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPointerMask.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.

Open Scope Z_scope.

Local Definition generated_round_board := sail_rva20s64_board_config 0x80000000.
Local Definition generated_round_handle := sail_scalar_physical_effects generated_round_board.
Local Definition generated_round_mem sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section GeneratedTypedMatcher.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).
Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

(** Admission itself guarantees that a canonical generated macro and the
    exact paired round exist for every related source boundary. *)
Definition scalar_exact_board_generated_typed_round_admission
    (i : macro_input) (s : ST.regstate) (mem : SailPhysicalMemory) : Prop :=
  forall sys h,
    mem = generated_round_mem sys ->
    boundary sys h s ->
    scalar_pmm_disabled s PrivM ->
    exists waiting' s' sys' h' trace' observation,
      sail_macro_step generated_round_handle (input_step_no i) (input_exit_wait i)
        (input_tick i) s mem waiting' s' (generated_round_mem sys') trace' /\
      scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s
        waiting' sys' h' s' trace' observation.

Theorem scalar_exact_board_generated_typed_round_admission_matcher i s mem :
  scalar_exact_board_generated_typed_round_admission i s mem ->
  forall sys h waiting s1 mem1 trace,
    mem = generated_round_mem sys ->
    boundary sys h s ->
    scalar_pmm_disabled s PrivM ->
    sail_macro_step generated_round_handle (input_step_no i) (input_exit_wait i)
      (input_tick i) s mem waiting s1 mem1 trace ->
    exists sys1 h1 observation,
      mem1 = generated_round_mem sys1 /\
      scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s
        waiting sys1 h1 s1 trace observation.
Proof.
  intros Hadmit sys h waiting s1 mem1 trace Hmem Hboundary Hpmm Hactual.
  destruct (Hadmit sys h Hmem Hboundary Hpmm)
    as (waiting' & s' & sys' & h' & trace' & observation & Hcanonical & Hround).
  destruct (sail_macro_step_deterministic generated_round_handle
    (input_step_no i) (input_exit_wait i) (input_tick i) s mem
    waiting s1 mem1 trace waiting' s' (generated_round_mem sys') trace'
    Hactual Hcanonical) as (Hwaiting & Hstate & Hmemory & Htrace).
  subst waiting' s' trace'.
  exists sys', h', observation.
  split; [exact Hmemory|exact Hround].
Qed.

End GeneratedTypedMatcher.
