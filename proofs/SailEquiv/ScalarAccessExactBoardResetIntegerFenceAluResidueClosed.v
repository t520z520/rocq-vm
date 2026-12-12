(** Cold-reset closure using the generated FENCE.I residue provider. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareFenceIForwardRoundCore.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardFenceIDecodeCompleteFocusedNoMem.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareFenceIFocusedDecodeProfile.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareAlignedFetchCallback.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareResidueTwoFetchCallback.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessDirectTranslationCache.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslationReflect.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace.
From RocqVMProofs.SailEquiv Require Import BareFetch.
From RocqVMProofs.SailEquiv Require Import RamChunks.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv.
From RocqVMProofs.SailEquiv Require Import PCBridge.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import TryStepSuccess.
From RocqVMProofs.SailEquiv Require Import IrqEquivTimerProfile.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import JumpAlignment.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import FenceEquiv.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareFenceIResidueProviderConcreteNoMem.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetIntegerFenceAluResidueLinear.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetIntegerFenceAluResidueColdWrapper.

Definition scalar_exact_board_reset_integer_fence_alu_residue_sail_relaxed_closed
    `{FO : FloatOps} ram disk sectors steps :=
  scalar_exact_board_reset_integer_fence_alu_residue_sail_relaxed
    ram disk sectors steps
    (scalar_exact_board_bare_fencei_both_residues_provider_concrete ram disk sectors).
