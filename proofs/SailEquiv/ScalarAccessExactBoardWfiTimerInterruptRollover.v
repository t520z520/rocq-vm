(** * Interrupt selection at and before CLINT rollover following WFI wake *)
From Stdlib Require Import List PeanoNat ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome IrqEquivSelect
  ScalarAccessExactBoardWfiWaitingSchedule ScalarAccessExactBoardWfiWaitingEndpoint
  ScalarAccessExactBoardWfiTimerCompare ScalarAccessExactBoardWfiTimerWake
  ScalarAccessExactBoardWfiTimerWakeSample ScalarAccessExactBoardWfiTimerInterruptSelection.

Import ListNotations.
Open Scope Z_scope.

Corollary scalar_exact_board_timer_interrupt_selection_after_wfi_without_wrap `{FloatOps}
    ram_size sys h inputs sysf hf :
  let board := sail_rva20s64_board_config ram_size in
  let compare := clint_get_mtimecmp (sys_clint sys) 0%nat in
  let count := scalar_clint_ticks_until_mtip (sys_clint sys) 0%nat in
  let sampled := Z.max (bv_unsigned (clint_mtime (sys_clint sys))) (bv_unsigned compare) in
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs
    (repeat HWfiIdle count ++ [HWfiWake]) sysf hf ->
  hart_priv h = PrivM ->
  csr_mie (hart_csr h) = Z_to_bv 64 128 ->
  bv_bit (csr_mstatus (hart_csr h)) mstatus_MIE_bit = true ->
  bv_bit (csr_mideleg (hart_csr h)) 7 = false ->
  sampled + 1 < 2 ^ 64 ->
  select_pending_interrupt (hart_csr hf) (hart_priv hf) (derive_irqs board sysf 0)
    (clint_mtime (sys_clint sysf)) =
    Some IrqMTimer.
Proof.
  intros board compare count sampled Hsource Hpriv Hmie Hglobal Hdeleg Hrange.
  pose proof (scalar_exact_board_timer_interrupt_selection_after_wfi
    ram_size sys h inputs sysf hf Hsource Hpriv Hmie Hglobal Hdeleg) as Hselected.
  change (select_pending_interrupt (hart_csr hf) (hart_priv hf) (derive_irqs board sysf 0)
     (clint_mtime (sys_clint sysf)) =
     if bool_decide (bv_unsigned compare <= (sampled + 1) mod 2 ^ 64)
     then Some IrqMTimer else None) in Hselected.
  pose proof (Z.le_max_r (bv_unsigned (clint_mtime (sys_clint sys)))
    (bv_unsigned compare)) as Hcompare.
  change (bv_unsigned compare <= sampled) in Hcompare.
  pose proof (proj1 (bv_unsigned_in_range 64 compare)) as Hnonneg.
  rewrite Z.mod_small in Hselected by lia.
  assert (Hpending : bool_decide (bv_unsigned compare <= sampled + 1) = true)
    by (apply bool_decide_true; lia).
  now rewrite Hpending in Hselected.
Qed.

Corollary scalar_exact_board_timer_interrupt_selection_after_wfi_at_wrap `{FloatOps}
    ram_size sys h inputs sysf hf :
  let board := sail_rva20s64_board_config ram_size in
  let compare := clint_get_mtimecmp (sys_clint sys) 0%nat in
  let count := scalar_clint_ticks_until_mtip (sys_clint sys) 0%nat in
  let sampled := Z.max (bv_unsigned (clint_mtime (sys_clint sys))) (bv_unsigned compare) in
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs
    (repeat HWfiIdle count ++ [HWfiWake]) sysf hf ->
  hart_priv h = PrivM ->
  csr_mie (hart_csr h) = Z_to_bv 64 128 ->
  bv_bit (csr_mstatus (hart_csr h)) mstatus_MIE_bit = true ->
  bv_bit (csr_mideleg (hart_csr h)) 7 = false ->
  sampled + 1 = 2 ^ 64 ->
  select_pending_interrupt (hart_csr hf) (hart_priv hf) (derive_irqs board sysf 0)
    (clint_mtime (sys_clint sysf)) =
    if bool_decide (bv_unsigned compare = 0) then Some IrqMTimer else None.
Proof.
  intros board compare count sampled Hsource Hpriv Hmie Hglobal Hdeleg Hrange.
  pose proof (scalar_exact_board_timer_interrupt_selection_after_wfi
    ram_size sys h inputs sysf hf Hsource Hpriv Hmie Hglobal Hdeleg) as Hselected.
  change (select_pending_interrupt (hart_csr hf) (hart_priv hf) (derive_irqs board sysf 0)
     (clint_mtime (sys_clint sysf)) =
     if bool_decide (bv_unsigned compare <= (sampled + 1) mod 2 ^ 64)
     then Some IrqMTimer else None) in Hselected.
  rewrite Hrange, Z.mod_same in Hselected by discriminate.
  pose proof (proj1 (bv_unsigned_in_range 64 compare)) as Hnonneg.
  assert (Hsame : bool_decide (bv_unsigned compare <= 0) = bool_decide (bv_unsigned compare = 0)).
  { destruct (Z.eq_dec (bv_unsigned compare) 0) as [Hzero | Hnonzero].
    - transitivity true; [apply bool_decide_true; lia|symmetry; now apply bool_decide_true].
    - transitivity false; [apply bool_decide_false; lia|symmetry; now apply bool_decide_false]. }
  now rewrite Hsame in Hselected.
Qed.
