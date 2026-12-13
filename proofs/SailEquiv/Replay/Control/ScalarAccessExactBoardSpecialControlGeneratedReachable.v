(** Reachability wrapper for the generated special-control union.  The
    pending-interrupt vector/status/EPC premises are consequences of the
    reset-reachable board schedule, so callers provide only the generated
    branch evidence. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart CSR FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import IrqEquivPriorityDispatch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPointerMask.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardPendingInterruptGeneratedMatcher.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardWfiEntryGeneratedMatcher.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaWfiIdleReplay.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardWfiIdleTypedMatcher.

From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardSpecialControlGeneratedUnion.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare ActualResetRHart.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardBeforeFetchClockMisa BoardCurrentPcAlignment.
Import ListNotations.

Open Scope Z_scope.

Local Definition reachable_special_board := sail_rva20s64_board_config 0x80000000.
Local Definition reachable_special_memory (sys : SysState) :=
  mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ReachableGeneratedSpecial.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

(** Generated-only cases deliberately omit the source-side guards carried by
    [scalar_exact_board_generated_special_admissible]. *)
Inductive scalar_exact_board_generated_special_generated_only
    (i : macro_input) (s : ST.regstate) (mem : SailPhysicalMemory) : Prop :=
| GeneratedOnlyPendingInterrupt :
    scalar_exact_board_pending_interrupt_generated_admissible i s mem ->
    scalar_exact_board_generated_special_generated_only i s mem
| GeneratedOnlyWfiEntry :
    scalar_exact_board_wfi_entry_generated_admissible i s mem ->
    scalar_exact_board_generated_special_generated_only i s mem
| GeneratedOnlyWfiIdle :
    scalar_exact_board_wfi_idle_admissible i s mem ->
    scalar_exact_board_generated_special_generated_only i s mem.

(** Turn a generated-only case into the existing union admission.  In the
    pending case, reset reachability gives legal EPC, supported trap-vector
    modes, legal MSTATUS mode bits, cleared GVA, and synchronized SD. *)
Lemma scalar_exact_board_generated_special_reachable_case
    i sys h s mem :
  mem = reachable_special_memory sys ->
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_pmm_disabled s PrivM ->
  scalar_exact_board_generated_special_generated_only i s mem ->
  scalar_exact_board_generated_special_admissible i sys h s.
Proof.
  intros Hmem Hinv Hpmm Hcase. subst mem.
  destruct Hcase as [Hpending | Hentry | Hidlerun].
  - destruct Hinv as (Hreach & _ & Hboundary).
    pose proof (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) as Hlookup.
    unfold scalar_board_reset_sys in Hreach.
    pose proof (reachable_board_current_pc_legal reachable_special_board
      ActualResetRHart.reset_pc [] initial_ram disk sectors sys 0%nat h
      eq_refl Hreach Hlookup) as Hepc.
    pose proof (scalar_board_reachable_before_fetch_trap_conditions
      reachable_special_board ActualResetRHart.reset_pc [] initial_ram disk sectors
      sys h Hreach Hlookup Hepc) as Hguards.
    apply GeneratedSpecialPendingInterrupt.
    + exact Hpending.
    + intro irq. destruct (Hguards irq) as (HM & HS & _). exact (conj HM HS).
    + exact Hepc.
    + exact (proj2 (proj2 (proj2 (Hguards IrqSTimer)))).
  - apply GeneratedSpecialWfiEntry. exact Hentry.
  - apply GeneratedSpecialWfiIdle; [exact Hpmm|].
    exact Hidlerun.
Qed.

Theorem scalar_exact_board_generated_special_generated_only_schedule_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_generated_special_generated_only.
Proof.
  intros i sys h s waiting s1 mem1 trace Hinv Hpmm Hadmit Hrun.
  pose proof (scalar_exact_board_generated_special_reachable_case
    i sys h s (reachable_special_memory sys) eq_refl Hinv Hpmm Hadmit) as Hcase.
  exact (scalar_exact_board_generated_special_typed_matcher
    initial_ram disk sectors i sys h s waiting s1 mem1 trace Hinv Hcase Hrun).
Qed.

End ReachableGeneratedSpecial.
