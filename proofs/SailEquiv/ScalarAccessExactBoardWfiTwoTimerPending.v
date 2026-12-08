(** * First pending WFI sample with machine and supervisor timers *)
From Stdlib Require Import List PeanoNat Arith.Compare_dec ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  SailBoardInputs MacroSchedule ScheduledOutcomeUniqueness SeqMacroOutcome
  IrqEquivTimer IrqEquivSelect IrqEquivSourceMipBridge
  ScalarAccessBoardExactPmaBoundary ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessExactBoardWfiIdleSuffix ScalarAccessExactBoardWfiWaitingSchedule
  ScalarAccessExactBoardWfiPendingSchedule ScalarAccessExactBoardWfiTimerCompare
  ScalarAccessExactBoardWfiTwoTimers.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_wfi_first_enabled_timer_pending sys h :
  let machine := scalar_clint_ticks_until_mtip (sys_clint sys) 0%nat in
  let supervisor := scalar_ticks_until_compare (sys_clint sys) (csr_stimecmp (hart_csr h)) in
  let first_pending := Nat.min machine supervisor in
  csr_mie (hart_csr h) = Z_to_bv 64 160 ->
  sstc_enabled (hart_csr h) = true ->
  (forall n, (n < first_pending)%nat ->
    scalar_wfi_sample_pending (hart_csr h) (sys_sig sys) (sys_clint sys) n = Z_to_bv 64 0) /\
  scalar_wfi_sample_pending (hart_csr h) (sys_sig sys) (sys_clint sys) first_pending <>
    Z_to_bv 64 0.
Proof.
  intros machine supervisor count Hmie Hstce.
  destruct (scalar_clint_first_mtip (sys_clint sys) 0%nat) as [Hm_quiet Hm_wake].
  destruct (scalar_timer_first_compare (sys_clint sys) (csr_stimecmp (hart_csr h)))
    as [Hs_quiet Hs_wake].
  split.
  - intros n Hn. unfold scalar_wfi_sample_pending.
    apply (proj2 (pending_interrupts_only_timers_quiet _ _ _ Hmie Hstce)).
    split.
    + change (clint_get_mtip (Nat.iter n clint_tick (sys_clint sys)) 0%nat = false).
      apply Hm_quiet. exact (Nat.lt_le_trans n count machine Hn (Nat.le_min_l _ _)).
    + apply Hs_quiet. exact (Nat.lt_le_trans n count supervisor Hn (Nat.le_min_r _ _)).
  - intro Hzero. unfold scalar_wfi_sample_pending in Hzero.
    apply (pending_interrupts_only_timers_quiet _ _ _ Hmie Hstce) in Hzero.
    destruct Hzero as (Hm & Hs).
    unfold count in Hm, Hs.
    destruct (le_lt_dec machine supervisor) as [Hm_first | Hs_first].
    + rewrite Nat.min_l in Hm by exact Hm_first.
      change (clint_get_mtip (Nat.iter machine clint_tick (sys_clint sys)) 0%nat = false) in Hm.
      assert (Himpossible : true = false) by exact (eq_trans (eq_sym Hm_wake) Hm).
      discriminate Himpossible.
    + rewrite Nat.min_r in Hs by (clear - Hs_first; lia).
      assert (Himpossible : true = false) by exact (eq_trans (eq_sym Hs_wake) Hs).
      discriminate Himpossible.
Qed.
