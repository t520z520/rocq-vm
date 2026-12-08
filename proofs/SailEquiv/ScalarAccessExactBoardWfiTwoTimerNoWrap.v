(** * A dual-timer wake selects an interrupt at its next nonwrapping sample *)
From Stdlib Require Import List PeanoNat ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome
  ScalarAccessExactBoardWfiWaitingSchedule ScalarAccessExactBoardWfiTimerCompare
  ScalarAccessExactBoardWfiTwoTimerSample.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_dual_timer_selection_without_wrap `{FloatOps}
    ram_size sys h inputs sysf hf :
  let board := sail_rva20s64_board_config ram_size in
  let clock := sys_clint sys in
  let machine := clint_get_mtimecmp clock 0%nat in
  let supervisor := csr_stimecmp (hart_csr h) in
  let count := Nat.min (scalar_clint_ticks_until_mtip clock 0%nat)
    (scalar_ticks_until_compare clock supervisor) in
  let sample := Z.max (bv_unsigned (clint_mtime clock))
    (Z.min (bv_unsigned machine) (bv_unsigned supervisor)) + 1 in
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs
    (repeat HWfiIdle count ++ [HWfiWake]) sysf hf ->
  hart_priv h = PrivS ->
  csr_mie (hart_csr h) = Z_to_bv 64 160 ->
  sstc_enabled (hart_csr h) = true ->
  bv_bit (csr_mstatus (hart_csr h)) mstatus_SIE_bit = true ->
  bv_bit (csr_mideleg (hart_csr h)) 7 = false ->
  bv_bit (csr_mideleg (hart_csr h)) 5 = true ->
  sample < 2 ^ 64 ->
  select_pending_interrupt (hart_csr hf) (hart_priv hf) (derive_irqs board sysf 0)
    (clint_mtime (sys_clint sysf)) =
    if bool_decide (bv_unsigned machine <= sample) then Some IrqMTimer else Some IrqSTimer.
Proof.
  intros board clock machine supervisor count sample Hsource Hpriv Hmie Hstce Hie Hmdeleg Hsdeleg Hnowrap.
  pose proof (scalar_exact_board_dual_timer_selection_closed_form ram_size sys h inputs sysf hf
    Hsource Hpriv Hmie Hstce Hie Hmdeleg Hsdeleg) as Hselected.
  change (select_pending_interrupt (hart_csr hf) (hart_priv hf) (derive_irqs board sysf 0)
    (clint_mtime (sys_clint sysf)) =
    if bool_decide (bv_unsigned machine <= sample mod 2 ^ 64) then Some IrqMTimer
    else if bool_decide (bv_unsigned supervisor <= sample mod 2 ^ 64)
         then Some IrqSTimer else None) in Hselected.
  assert (Hnonnegative : 0 <= sample).
  { unfold sample.
    pose proof (proj1 (bv_unsigned_in_range 64 (clint_mtime clock))).
    pose proof (Z.le_max_l (bv_unsigned (clint_mtime clock))
      (Z.min (bv_unsigned machine) (bv_unsigned supervisor))). lia. }
  rewrite (Z.mod_small sample (2 ^ 64)) in Hselected by lia.
  rewrite Hselected.
  destruct (bool_decide (bv_unsigned machine <= sample)) eqn:Hmachine; [reflexivity|].
  apply bool_decide_eq_false in Hmachine.
  assert (Hdeadline : Z.min (bv_unsigned machine) (bv_unsigned supervisor) <= sample).
  { unfold sample.
    pose proof (Z.le_max_r (bv_unsigned (clint_mtime clock))
      (Z.min (bv_unsigned machine) (bv_unsigned supervisor))). lia. }
  assert (Hsupervisor : bv_unsigned supervisor <= sample).
  { destruct (Z_le_gt_dec (bv_unsigned machine) (bv_unsigned supervisor)) as [Horder|Horder].
    - rewrite Z.min_l in Hdeadline by exact Horder. contradiction.
    - rewrite Z.min_r in Hdeadline by lia. exact Hdeadline. }
  now rewrite (bool_decide_true _ Hsupervisor).
Qed.
