(** Include generated interrupt and WFI rounds in an ordered MMIO schedule. *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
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
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require Import RamReadAdapter.
From RocqVMProofs.SailEquiv Require Import RamWriteAdapter.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import ScheduledOutcomeUniqueness.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary.
From RocqVMProofs.SailEquiv Require Import DirectRelaxedBoard.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardMachinePmmFramedChain.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardMachinePmmLegalize.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaMixedRawDataTrapReplay.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaDataOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaMmioTraceReplay.
From RocqVMProofs.SailEquiv Require Import IrqEquivPriorityDispatch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPointerMask.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardPendingInterruptGeneratedMatcher.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardWfiEntryGeneratedMatcher.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaWfiIdleReplay.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardWfiIdleTypedMatcher.

From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardSpecialControlGeneratedUnion.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare ActualResetRHart.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardBeforeFetchClockMisa BoardCurrentPcAlignment.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardSpecialControlGeneratedReachable.


Open Scope Z_scope.

Section SpecialControlMmio.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Lemma scalar_exact_board_mmio_trace_matcher_from_ram_outcome admissible :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors admissible ->
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors admissible.
Proof.
  intros Hmatch i sys h s waiting s1 mem1 trace [Hboundary Hpmm] Hadmit Hrun.
  destruct (Hmatch i sys h s waiting s1 mem1 trace Hboundary Hpmm Hadmit Hrun)
    as (sys1 & h1 & observation & Hmemory & Hround).
  destruct Hround as [Hsource Hobserved Hclocked Hnext Hcontrols].
  exists sys1, h1, observation.
  split; [exact Hmemory|]. split.
  - exact (conj Hnext (scalar_board_machine_pmm_disabled_of_controls s s1 Hcontrols Hpmm)).
  - eapply ScalarMmioTraceFromDataRound. apply ScalarDataOutcomeRam. constructor; assumption.
Qed.

Theorem scalar_exact_board_special_control_or_mmio_matcher mmio :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors mmio ->
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (fun i s mem => scalar_exact_board_generated_special_generated_only i s mem \/
       mmio i s mem).
Proof.
  intro Hmmio.
  pose proof (scalar_exact_board_mmio_trace_matcher_from_ram_outcome _
    (scalar_exact_board_generated_special_generated_only_schedule_matcher
      initial_ram disk sectors)) as Hspecial.
  intros i sys h s waiting s1 mem1 trace Hboundary [Hspecial_admit | Hmmio_admit] Hrun.
  - exact (Hspecial i sys h s waiting s1 mem1 trace Hboundary Hspecial_admit Hrun).
  - exact (Hmmio i sys h s waiting s1 mem1 trace Hboundary Hmmio_admit Hrun).
Qed.

Theorem scalar_exact_board_replay_special_control_or_mmio_from_reset
    mmio inputs boundaries sf memf :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let s0 := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let memory := fun sys => mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors mmio ->
  sail_macro_schedule (sail_scalar_physical_effects board)
    (fun i s mem => scalar_exact_board_generated_special_generated_only i s mem \/
      mmio i s mem)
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
  - exact (scalar_exact_board_special_control_or_mmio_matcher mmio Hmmio).
  - exact Hschedule.
Qed.

End SpecialControlMmio.
