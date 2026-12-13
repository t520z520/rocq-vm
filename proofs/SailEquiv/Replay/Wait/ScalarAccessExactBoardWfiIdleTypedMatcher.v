(** * Typed WFI idle replay selected by the generated wake probe *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardWfiIdleTypedRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaWfiIdleReplay.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailRunDeterminism.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv.
From RocqVMProofs.SailEquiv Require Import IrqEquivTimerProfile.
From RocqVMProofs.SailEquiv Require Import IrqEquivSelect.
From RocqVMProofs.SailEquiv Require Import IrqEquivSourceMipBridge.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import ScalarAccessWfiWakeDecision.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSampledNoIrq.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslationReflect.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_wfi_idle_typed_matcher `{FloatOps}
    (ram : RamState) (disk : gmap Z byte) (sectors : Z) :
  scalar_exact_board_ram_outcome_matcher ram disk sectors scalar_exact_board_wfi_idle_admissible.
Proof.
  intros i sys h s waiting final mem_final actual Hinv _ Hadmit Hactual.
  set (board := sail_rva20s64_board_config 0x80000000).
  set (mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)).
  set (handle := sail_scalar_physical_effects board).
  destruct Hadmit as (Hexit & [Hticks _] & [info Hwaiting] & probe & Hprobe).
  pose proof Hinv as (_ & _ & Hboundary).
  pose proof (R_hart_wait _ _ (scalar_exact_boundary_hart _ _ _ _ Hboundary)) as Hwait_rel.
  assert (Hwait : hart_wait h = true).
  { apply (proj2 (proj1 Hwait_rel)). exists ST.WAIT_WFI, info. exact Hwaiting. }
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s (input_step_no i) false Hboundary)
    as (_ & Hinputs & Hmask & Hsample & _ & _ & _ & Hmisa).
  set (sampled := sample_retirement_state (sail_mip_before_callback s)) in *.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa sampled))
    (MachineWord.N_to_word 1 1) = true) by (rewrite Hmisa; reflexivity).
  assert (Hsample_inputs : source_sail_mip_boundary (hart_csr h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) sampled).
  { apply scalar_sample_retirement_mip_boundary. exact Hinputs. }
  assert (Hsample_mask : six_irq_mask (sail_mip_raw sampled)).
  { unfold sail_mip_raw, sampled. now rewrite sample_retirement_lookup_other by reflexivity. }
  set (pending := pending_interrupts (hart_csr h) (derive_irqs board sys 0) (clint_mtime (sys_clint sys))).
  destruct (sail_wfi_should_wake_matches_pending reject_effects h sampled
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) Hsample HS Hsample_inputs Hsample_mask)
    as (t_wake & Hwake).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hwake Hprobe) as (Hdecision & _ & _).
  assert (Hquiet : pending = Z_to_bv 64 0).
  { destruct (decide (pending = Z_to_bv 64 0)) as [Hquiet|Hpending]; [exact Hquiet|].
    assert (Htrue : bool_decide (pending <> Z_to_bv 64 0) = true) by now apply bool_decide_true.
    change (bool_decide (pending <> Z_to_bv 64 0) = false) in Hdecision.
    rewrite Htrue in Hdecision. discriminate. }
  destruct (scalar_exact_board_wfi_idle_typed_round ram disk sectors i sys h s
    Hinv Hwait Hquiet Hexit Hticks) as (trace & Hround & Hcanonical).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hcanonical)
    as (Hwaiting_result & Hfinal & Hmem & Htrace).
  subst waiting final actual.
  do 3 eexists. exact (conj Hmem Hround).
Qed.
