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
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedRamRound.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaGeneratedTypedMatcher.

Open Scope Z_scope.

Local Definition generated_round_board := sail_rva20s64_board_config 0x80000000.
Local Definition generated_round_handle := sail_scalar_physical_effects generated_round_board.
Local Definition generated_round_mem sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section GeneratedObservedMatcher.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).
Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

(** Existing observed RAM coverage, lifted to the same per-Sail-input
    admission shape. *)
Definition scalar_exact_board_observed_ram_round_admission
    (i : macro_input) (s : ST.regstate) (mem : SailPhysicalMemory) : Prop :=
  forall sys h,
    mem = generated_round_mem sys ->
    boundary sys h s ->
    forall waiting s1 mem1 trace,
      sail_macro_step generated_round_handle (input_step_no i) (input_exit_wait i)
        (input_tick i) s mem waiting s1 mem1 trace ->
      scalar_exact_board_observed_ram_round_covered i sys h s waiting trace.

Definition scalar_exact_board_generated_or_observed_admission
    (i : macro_input) (s : ST.regstate) (mem : SailPhysicalMemory) : Prop :=
  scalar_exact_board_generated_typed_round_admission initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_ram_round_admission i s mem.

Theorem scalar_exact_board_generated_or_observed_ram_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_generated_or_observed_admission.
Proof.
  intros i sys h s waiting s1 mem1 trace Hboundary Hpmm [Hgenerated|Hobserved] Hactual.
  - destruct (scalar_exact_board_generated_typed_round_admission_matcher
      initial_ram disk sectors i s (generated_round_mem sys) Hgenerated
      sys h waiting s1 mem1 trace eq_refl Hboundary Hpmm Hactual)
      as (sys1 & h1 & observation & Hmem & Hround).
    exists sys1, h1, observation. auto.
  - pose proof (Hobserved sys h eq_refl Hboundary waiting s1 mem1 trace Hactual)
      as Hcoverage.
    destruct (scalar_exact_board_match_observed_ram_round
      initial_ram disk sectors i sys h s waiting s1 mem1 trace
      Hboundary Hpmm Hcoverage Hactual)
      as (_Hexit & _Htick & sys1 & h1 & txns & Hsource & Hclocked
        & Hnext & Hwaiting & Hmem & Hcontrols).
    destruct Hcoverage as (_Hexit' & _Htick' & Hretired & _Hroutes).
    rewrite <- _Hexit in Hretired.
    exists sys1, h1, (mkHartMacroObservation HRetired txns).
    split; [exact Hmem|].
    constructor; [exact Hsource|exact Hretired|exact Hclocked|exact Hnext|exact Hcontrols].
Qed.

End GeneratedObservedMatcher.
