(** * Closed form for the active clock sample after the first timer wake *)
From Stdlib Require Import List PeanoNat ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome ScalarAccessExactBoardWfiWaitingSchedule
  ScalarAccessExactBoardWfiTimerCompare ScalarAccessExactBoardWfiTimerWakeSample
  ScalarAccessExactBoardWfiTwoTimerPriority.

Import ListNotations.

Open Scope Z_scope.

Lemma scalar_clint_mtime_after_first_of_two_compares clock machine supervisor :
  let count := Nat.min (scalar_ticks_until_compare clock machine)
    (scalar_ticks_until_compare clock supervisor) in
  let deadline := Z.min (bv_unsigned machine) (bv_unsigned supervisor) in
  bv_unsigned (clint_mtime (Nat.iter (S count) clint_tick clock)) =
    (Z.max (bv_unsigned (clint_mtime clock)) deadline + 1) mod 2 ^ 64.
Proof.
  cbn beta zeta.
  destruct (Z_le_gt_dec (bv_unsigned machine) (bv_unsigned supervisor)) as [Horder|Horder].
  - assert (Hcount : (scalar_ticks_until_compare clock machine <=
      scalar_ticks_until_compare clock supervisor)%nat).
    { unfold scalar_ticks_until_compare. lia. }
    rewrite Nat.min_l by exact Hcount.
    rewrite Z.min_l by exact Horder.
    exact (scalar_clint_mtime_after_first_compare clock machine).
  - assert (Hcount : (scalar_ticks_until_compare clock supervisor <=
      scalar_ticks_until_compare clock machine)%nat).
    { unfold scalar_ticks_until_compare. lia. }
    rewrite Nat.min_r by exact Hcount.
    rewrite Z.min_r by lia.
    exact (scalar_clint_mtime_after_first_compare clock supervisor).
Qed.

Corollary scalar_clint_active_timer_pair_after_first_wake clock hid supervisor :
  let machine := clint_get_mtimecmp clock hid in
  let count := Nat.min (scalar_clint_ticks_until_mtip clock hid)
    (scalar_ticks_until_compare clock supervisor) in
  let next := Nat.iter (S count) clint_tick clock in
  let sample := (Z.max (bv_unsigned (clint_mtime clock))
    (Z.min (bv_unsigned machine) (bv_unsigned supervisor)) + 1) mod 2 ^ 64 in
  clint_get_mtip next hid = bool_decide (bv_unsigned machine <= sample) /\
  bool_decide (bv_unsigned supervisor <= bv_unsigned (clint_mtime next)) =
    bool_decide (bv_unsigned supervisor <= sample).
Proof.
  intros machine count next sample.
  assert (Htime : bv_unsigned (clint_mtime next) = sample).
  { exact (scalar_clint_mtime_after_first_of_two_compares clock machine supervisor). }
  split.
  - unfold next, clint_get_mtip. rewrite scalar_clint_iter_mtimecmp.
    change (bool_decide (bv_unsigned machine <= bv_unsigned (clint_mtime next)) =
      bool_decide (bv_unsigned machine <= sample)).
    now rewrite Htime.
  - now rewrite Htime.
Qed.

Corollary scalar_exact_board_dual_timer_selection_closed_form `{FloatOps}
    ram_size sys h inputs sysf hf :
  let board := sail_rva20s64_board_config ram_size in
  let clock := sys_clint sys in
  let machine := clint_get_mtimecmp clock 0%nat in
  let supervisor := csr_stimecmp (hart_csr h) in
  let count := Nat.min (scalar_clint_ticks_until_mtip clock 0%nat)
    (scalar_ticks_until_compare clock supervisor) in
  let sample := (Z.max (bv_unsigned (clint_mtime clock))
    (Z.min (bv_unsigned machine) (bv_unsigned supervisor)) + 1) mod 2 ^ 64 in
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs
    (repeat HWfiIdle count ++ [HWfiWake]) sysf hf ->
  hart_priv h = PrivS ->
  csr_mie (hart_csr h) = Z_to_bv 64 160 ->
  sstc_enabled (hart_csr h) = true ->
  bv_bit (csr_mstatus (hart_csr h)) mstatus_SIE_bit = true ->
  bv_bit (csr_mideleg (hart_csr h)) 7 = false ->
  bv_bit (csr_mideleg (hart_csr h)) 5 = true ->
  select_pending_interrupt (hart_csr hf) (hart_priv hf) (derive_irqs board sysf 0)
    (clint_mtime (sys_clint sysf)) =
    if bool_decide (bv_unsigned machine <= sample) then Some IrqMTimer
    else if bool_decide (bv_unsigned supervisor <= sample) then Some IrqSTimer else None.
Proof.
  intros board clock machine supervisor count sample Hsource Hpriv Hmie Hstce Hie Hmdeleg Hsdeleg.
  pose proof (scalar_exact_board_dual_timer_priority_after_wfi ram_size sys h inputs sysf hf
    Hsource Hpriv Hmie Hstce Hie Hmdeleg Hsdeleg) as Hselected.
  change (select_pending_interrupt (hart_csr hf) (hart_priv hf) (derive_irqs board sysf 0)
    (clint_mtime (sys_clint sysf)) =
    if clint_get_mtip (Nat.iter (S count) clint_tick clock) 0%nat then Some IrqMTimer
    else if bool_decide (bv_unsigned supervisor <=
       bv_unsigned (clint_mtime (Nat.iter (S count) clint_tick clock)))
    then Some IrqSTimer else None) in Hselected.
  destruct (scalar_clint_active_timer_pair_after_first_wake clock 0%nat supervisor) as [Hm Hs].
  change (clint_get_mtip (Nat.iter (S count) clint_tick clock) 0%nat =
    bool_decide (bv_unsigned machine <= sample)) in Hm.
  change (bool_decide (bv_unsigned supervisor <=
    bv_unsigned (clint_mtime (Nat.iter (S count) clint_tick clock))) =
    bool_decide (bv_unsigned supervisor <= sample)) in Hs.
  now rewrite Hm, Hs in Hselected.
Qed.
