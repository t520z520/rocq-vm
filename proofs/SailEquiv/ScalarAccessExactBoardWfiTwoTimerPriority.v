(** * Priority when both timers can wake an S-mode Hart *)
From Stdlib Require Import List PeanoNat ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome IrqEquivSourceMipBridge IrqEquivTimer IrqEquivSelect
  ScalarAccessExactBoardWfiWaitingSchedule ScalarAccessExactBoardWfiWaitingEndpoint
  ScalarAccessExactBoardWfiTimerCompare ScalarAccessExactBoardWfiTimerWake
  ScalarAccessExactBoardWfiTimerWakeSample ScalarAccessExactBoardWfiSupervisorTimer.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_select_machine_before_delegated_supervisor_timer cs irqs now :
  csr_mie cs = Z_to_bv 64 160 ->
  sstc_enabled cs = true ->
  bv_bit (csr_mstatus cs) mstatus_SIE_bit = true ->
  bv_bit (csr_mideleg cs) 7 = false ->
  bv_bit (csr_mideleg cs) 5 = true ->
  select_pending_interrupt cs PrivS irqs now =
    if irq_mtip irqs then Some IrqMTimer
    else if bool_decide (bv_unsigned (csr_stimecmp cs) <= bv_unsigned now)
         then Some IrqSTimer else None.
Proof.
  intros Hmie Hstce Hsie Hmachine Hsupervisor.
  unfold select_pending_interrupt. cbn beta iota zeta.
  rewrite Hsie.
  unfold pick_highest_irq, pending_interrupts. rewrite Hmie.
  repeat rewrite bv_bit_and_64.
  repeat rewrite bv_bit_not_64 by lia.
  repeat match goal with
    | |- context [bv_bit (Z_to_bv 64 160) ?index] =>
        let value := eval vm_compute in (bv_bit (Z_to_bv 64 160) index) in
        replace (bv_bit (Z_to_bv 64 160) index) with value by reflexivity
    end.
  rewrite Hmachine, Hsupervisor.
  cbn [negb].
  repeat rewrite Bool.andb_false_r.
  repeat rewrite Bool.andb_true_r.
  rewrite get_mip_bit7, get_mip_bit5_exact, Hstce.
  destruct (irq_mtip irqs); reflexivity.
Qed.

Local Definition wfi_sti_controls h :=
  (hart_priv h, csr_mie (hart_csr h), csr_mideleg (hart_csr h), csr_mstatus (hart_csr h),
   csr_stimecmp (hart_csr h), sstc_enabled (hart_csr h)).

Local Lemma scalar_wfi_wake_sti_controls h count :
  wfi_sti_controls (retire_waiting_wfi (Nat.iter count tick_waiting_hart h)) =
    wfi_sti_controls h.
Proof.
  induction count as [|count IH]; [reflexivity|].
  change (wfi_sti_controls (retire_waiting_wfi (Nat.iter count tick_waiting_hart h)) =
    wfi_sti_controls h).
  exact IH.
Qed.

Local Lemma scalar_wfi_source_schedule_length `{FloatOps}
    ram_size sys h inputs labels sysf hf :
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs labels sysf hf ->
  length inputs = length labels.
Proof.
  induction 1; cbn [length]; congruence.
Qed.

Theorem scalar_exact_board_dual_timer_priority_after_wfi `{FloatOps}
    ram_size sys h inputs sysf hf :
  let board := sail_rva20s64_board_config ram_size in
  let compare := csr_stimecmp (hart_csr h) in
  let count := Nat.min (scalar_clint_ticks_until_mtip (sys_clint sys) 0%nat)
    (scalar_ticks_until_compare (sys_clint sys) compare) in
  let next_clock := Nat.iter (S count) clint_tick (sys_clint sys) in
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
    if clint_get_mtip next_clock 0%nat then Some IrqMTimer
    else if bool_decide (bv_unsigned compare <= bv_unsigned (clint_mtime next_clock))
         then Some IrqSTimer else None.
Proof.
  intros board compare count next_clock Hsource Hpriv Hmie Hstce Hsie Hmachine Hsupervisor.
  pose proof (scalar_exact_board_source_wfi_wake_endpoint _ _ _ _ _ _ _
    Hsource count eq_refl) as Hhart.
  pose proof (scalar_exact_board_source_waiting_schedule_physical_state _ _ _ _ _ _ _ Hsource)
    as (Hclint & _ & _).
  pose proof (scalar_wfi_source_schedule_length _ _ _ _ _ _ _ Hsource) as Hlength.
  rewrite app_length, repeat_length in Hlength.
  assert (Hrounds : length inputs = S count) by (clear - Hlength; cbn [length] in Hlength; lia).
  rewrite Hrounds in Hclint.
  pose proof (scalar_wfi_wake_sti_controls h count) as Hcontrols.
  rewrite <- Hhart in Hcontrols.
  unfold wfi_sti_controls in Hcontrols.
  assert (Hprivf : hart_priv hf = PrivS) by congruence.
  assert (Hmief : csr_mie (hart_csr hf) = Z_to_bv 64 160) by congruence.
  assert (Hmstatusf : csr_mstatus (hart_csr hf) = csr_mstatus (hart_csr h)) by congruence.
  assert (Hmidelegf : csr_mideleg (hart_csr hf) = csr_mideleg (hart_csr h)) by congruence.
  assert (Hstcef : sstc_enabled (hart_csr hf) = true) by congruence.
  assert (Hcomparef : csr_stimecmp (hart_csr hf) = compare) by (unfold compare; congruence).
  assert (Hsief : bv_bit (csr_mstatus (hart_csr hf)) mstatus_SIE_bit = true).
  { rewrite Hmstatusf. exact Hsie. }
  assert (Hmdelegf : bv_bit (csr_mideleg (hart_csr hf)) 7 = false).
  { rewrite Hmidelegf. exact Hmachine. }
  assert (Hsdelegf : bv_bit (csr_mideleg (hart_csr hf)) 5 = true).
  { rewrite Hmidelegf. exact Hsupervisor. }
  rewrite Hprivf, (scalar_select_machine_before_delegated_supervisor_timer
    (hart_csr hf) (derive_irqs board sysf 0) (clint_mtime (sys_clint sysf))
    Hmief Hstcef Hsief Hmdelegf Hsdelegf).
  assert (Htimer : irq_mtip (derive_irqs board sysf 0) = clint_get_mtip (sys_clint sysf) 0%nat)
    by reflexivity.
  now rewrite Htimer, Hcomparef, Hclint.
Qed.
