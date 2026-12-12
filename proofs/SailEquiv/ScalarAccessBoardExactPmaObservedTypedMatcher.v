(** Lift observed LOAD and STORE coverage into the common typed RAM replay. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunBindInversion SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge
  SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule IrqEquivUpdateFull MemComposition
  ScalarAccessPointerMask ScalarAccessBoardControls ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessObservedRetirementActive
  ScalarAccessBoardClockSchedule ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaReachableLoadReflect ScalarAccessBoardExactPmaReachableStoreReflect.
From stdpp Require Import gmap.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedRamRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.

Open Scope Z_scope.

Section ObservedTypedMatcher.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition handle := sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_ram_typed_admission
    (policy : scalar_exact_board_ram_store_cache_policy)
    (i : macro_input) (s : ST.regstate) (mem : SailPhysicalMemory) : Prop :=
  forall sys h,
    mem = board_memory sys ->
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
    forall waiting s1 mem1 trace,
      sail_macro_step handle (input_step_no i) (input_exit_wait i)
        (input_tick i) s mem waiting s1 mem1 trace ->
      scalar_exact_board_observed_ram_round_covered_with_cache_policy
        policy i sys h s waiting trace.

Theorem scalar_exact_board_observed_ram_typed_matcher policy :
  scalar_exact_board_ram_store_cache_policy_sound policy ->
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    (scalar_exact_board_observed_ram_typed_admission policy).
Proof.
  intros Hsound i sys h s waiting s1 mem1 trace Hboundary Hpmm Hadmit Hactual.
  pose proof (Hadmit sys h eq_refl Hboundary waiting s1 mem1 trace Hactual) as Hcoverage.
  destruct (scalar_exact_board_match_observed_ram_round_with_cache_policy policy
    initial_ram disk sectors i sys h s waiting s1 mem1 trace
    Hsound Hboundary Hpmm Hcoverage Hactual)
    as (Hexit & _ & sys1 & h1 & txns & Hsource & Hclocked
      & Hnext & _ & Hmem & Hcontrols).
  destruct Hcoverage as (_ & _ & Hretired & _).
  rewrite <- Hexit in Hretired.
  exists sys1, h1, (mkHartMacroObservation HRetired txns).
  split; [exact Hmem|].
  constructor; [exact Hsource|exact Hretired|exact Hclocked|exact Hnext|exact Hcontrols].
Qed.

End ObservedTypedMatcher.
