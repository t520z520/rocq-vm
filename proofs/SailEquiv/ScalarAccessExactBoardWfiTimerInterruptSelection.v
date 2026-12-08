(** * Machine timer interrupt selection on the sample following WFI wake *)
From Stdlib Require Import List PeanoNat ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome IrqEquivSelect
  ScalarAccessExactBoardWfiWaitingSchedule ScalarAccessExactBoardWfiWaitingEndpoint
  ScalarAccessExactBoardWfiTimerCompare ScalarAccessExactBoardWfiTimerWake
  ScalarAccessExactBoardWfiTimerWakeSample.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_select_only_machine_timer cs irqs now :
  csr_mie cs = Z_to_bv 64 128 ->
  bv_bit (csr_mstatus cs) mstatus_MIE_bit = true ->
  bv_bit (csr_mideleg cs) 7 = false ->
  select_pending_interrupt cs PrivM irqs now =
    if irq_mtip irqs then Some IrqMTimer else None.
Proof.
  intros Hmie Hglobal Hdeleg.
  unfold select_pending_interrupt. cbn beta iota zeta.
  rewrite Hglobal, pending_interrupts_only_machine_timer by exact Hmie.
  destruct (irq_mtip irqs).
  - assert (H11 : bv_bit (bv_and (Z_to_bv 64 128) (bv_not (csr_mideleg cs))) 11 = false)
      by (rewrite bv_bit_and_64; change (false && bv_bit (bv_not (csr_mideleg cs)) 11 = false);
          reflexivity).
    assert (H3 : bv_bit (bv_and (Z_to_bv 64 128) (bv_not (csr_mideleg cs))) 3 = false)
      by (rewrite bv_bit_and_64; change (false && bv_bit (bv_not (csr_mideleg cs)) 3 = false);
          reflexivity).
    assert (H7 : bv_bit (bv_and (Z_to_bv 64 128) (bv_not (csr_mideleg cs))) 7 = true).
    { rewrite bv_bit_and_64, bv_bit_not_64 by lia.
      rewrite Hdeleg. reflexivity. }
    now rewrite (pick_highest_irq_mti _ H11 H3 H7).
  - assert (Hempty : bv_and (Z_to_bv 64 0) (bv_not (csr_mideleg cs)) = Z_to_bv 64 0).
    { apply bv_eq. rewrite bv_and_unsigned.
      change (Z.land 0 (bv_unsigned (bv_not (csr_mideleg cs))) = 0).
      apply Z.land_0_l. }
    now rewrite Hempty.
Qed.

Local Definition wfi_timer_irq_controls h :=
  (hart_priv h, csr_mie (hart_csr h), csr_mideleg (hart_csr h), csr_mstatus (hart_csr h)).

Local Lemma scalar_wfi_wake_irq_controls h count :
  wfi_timer_irq_controls (retire_waiting_wfi (Nat.iter count tick_waiting_hart h)) =
    wfi_timer_irq_controls h.
Proof.
  induction count as [|count IH]; [reflexivity|].
  change (wfi_timer_irq_controls (retire_waiting_wfi (Nat.iter count tick_waiting_hart h)) =
    wfi_timer_irq_controls h).
  exact IH.
Qed.

Local Lemma scalar_wfi_source_schedule_length `{FloatOps}
    ram_size sys h inputs labels sysf hf :
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs labels sysf hf ->
  length inputs = length labels.
Proof.
  induction 1; cbn [length]; congruence.
Qed.

Theorem scalar_exact_board_timer_interrupt_selection_after_wfi `{FloatOps}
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
  select_pending_interrupt (hart_csr hf) (hart_priv hf) (derive_irqs board sysf 0)
    (clint_mtime (sys_clint sysf)) =
    if bool_decide (bv_unsigned compare <= (sampled + 1) mod 2 ^ 64)
    then Some IrqMTimer else None.
Proof.
  intros board compare count sampled Hsource Hpriv Hmie Hglobal Hdeleg.
  pose proof (scalar_exact_board_source_wfi_wake_endpoint _ _ _ _ _ _ _
    Hsource count eq_refl) as Hhart.
  pose proof (scalar_exact_board_source_waiting_schedule_physical_state _ _ _ _ _ _ _ Hsource)
    as (Hclint & _ & _).
  pose proof (scalar_wfi_source_schedule_length _ _ _ _ _ _ _ Hsource) as Hlength.
  rewrite app_length, repeat_length in Hlength.
  assert (Hrounds : length inputs = S count) by (clear - Hlength; cbn [length] in Hlength; lia).
  rewrite Hrounds in Hclint.
  pose proof (scalar_wfi_wake_irq_controls h count) as Hcontrols.
  rewrite <- Hhart in Hcontrols.
  unfold wfi_timer_irq_controls in Hcontrols.
  assert (Hprivf : hart_priv hf = PrivM) by congruence.
  assert (Hmief : csr_mie (hart_csr hf) = Z_to_bv 64 128) by congruence.
  assert (Hmstatusf : csr_mstatus (hart_csr hf) = csr_mstatus (hart_csr h)) by congruence.
  assert (Hmidelegf : csr_mideleg (hart_csr hf) = csr_mideleg (hart_csr h)) by congruence.
  rewrite Hprivf, scalar_select_only_machine_timer.
  - change ((if clint_get_mtip (sys_clint sysf) 0%nat then Some IrqMTimer else None) =
      (if bool_decide (bv_unsigned compare <= (sampled + 1) mod 2 ^ 64)
       then Some IrqMTimer else None)).
    assert (Hpending_after : clint_get_mtip (sys_clint sysf) 0%nat =
        bool_decide (bv_unsigned compare <= (sampled + 1) mod 2 ^ 64)).
    { rewrite Hclint. exact (scalar_clint_mtip_after_first_wake (sys_clint sys) 0%nat). }
    now rewrite Hpending_after.
  - exact Hmief.
  - now rewrite Hmstatusf.
  - now rewrite Hmidelegf.
Qed.

Corollary scalar_exact_board_wfi_wake_with_global_machine_interrupts_disabled `{FloatOps}
    ram_size sys h inputs sysf hf count :
  let board := sail_rva20s64_board_config ram_size in
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs
    (repeat HWfiIdle count ++ [HWfiWake]) sysf hf ->
  hart_priv h = PrivM ->
  bv_bit (csr_mstatus (hart_csr h)) mstatus_MIE_bit = false ->
  select_pending_interrupt (hart_csr hf) (hart_priv hf) (derive_irqs board sysf 0)
    (clint_mtime (sys_clint sysf)) = None.
Proof.
  intros board Hsource Hpriv Hdisabled.
  pose proof (scalar_exact_board_source_wfi_wake_endpoint _ _ _ _ _ _ _
    Hsource count eq_refl) as Hhart.
  pose proof (scalar_wfi_wake_irq_controls h count) as Hcontrols.
  rewrite <- Hhart in Hcontrols.
  unfold wfi_timer_irq_controls in Hcontrols.
  assert (Hprivf : hart_priv hf = PrivM) by congruence.
  assert (Hmstatusf : csr_mstatus (hart_csr hf) = csr_mstatus (hart_csr h)) by congruence.
  rewrite Hprivf. unfold select_pending_interrupt. cbn beta iota zeta.
  rewrite Hmstatusf, Hdisabled. reflexivity.
Qed.
