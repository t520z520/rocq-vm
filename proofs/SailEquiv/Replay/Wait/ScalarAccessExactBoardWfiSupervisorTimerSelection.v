(** * Delegated supervisor timer selection following an S-mode WFI wake *)
From Stdlib Require Import List PeanoNat ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome IrqEquivSelect
  ScalarAccessExactBoardWfiWaitingSchedule ScalarAccessExactBoardWfiWaitingEndpoint
  ScalarAccessExactBoardWfiTimerCompare ScalarAccessExactBoardWfiTimerWake
  ScalarAccessExactBoardWfiTimerWakeSample ScalarAccessExactBoardWfiSupervisorTimer.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_select_only_delegated_sti cs irqs now :
  csr_mie cs = Z_to_bv 64 32 ->
  sstc_enabled cs = true ->
  bv_bit (csr_mstatus cs) mstatus_SIE_bit = true ->
  bv_bit (csr_mideleg cs) 5 = true ->
  select_pending_interrupt cs PrivS irqs now =
    if bool_decide (bv_unsigned (csr_stimecmp cs) <= bv_unsigned now)
    then Some IrqSTimer else None.
Proof.
  intros Hmie Hstce Hsie Hdeleg.
  unfold select_pending_interrupt. cbn beta iota zeta.
  rewrite Hsie, pending_interrupts_only_supervisor_timer by assumption.
  destruct (bool_decide (bv_unsigned (csr_stimecmp cs) <= bv_unsigned now)); [|reflexivity].
  unfold pick_highest_irq.
  repeat rewrite bv_bit_and_64.
  repeat rewrite bv_bit_not_64 by lia.
  now rewrite Hdeleg.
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

Theorem scalar_exact_board_supervisor_timer_selection_after_wfi `{FloatOps}
    ram_size sys h inputs sysf hf :
  let board := sail_rva20s64_board_config ram_size in
  let compare := csr_stimecmp (hart_csr h) in
  let count := scalar_ticks_until_compare (sys_clint sys) compare in
  let sampled := Z.max (bv_unsigned (clint_mtime (sys_clint sys))) (bv_unsigned compare) in
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs
    (repeat HWfiIdle count ++ [HWfiWake]) sysf hf ->
  hart_priv h = PrivS ->
  csr_mie (hart_csr h) = Z_to_bv 64 32 ->
  sstc_enabled (hart_csr h) = true ->
  bv_bit (csr_mstatus (hart_csr h)) mstatus_SIE_bit = true ->
  bv_bit (csr_mideleg (hart_csr h)) 5 = true ->
  select_pending_interrupt (hart_csr hf) (hart_priv hf) (derive_irqs board sysf 0)
    (clint_mtime (sys_clint sysf)) =
    if bool_decide (bv_unsigned compare <= (sampled + 1) mod 2 ^ 64)
    then Some IrqSTimer else None.
Proof.
  intros board compare count sampled Hsource Hpriv Hmie Hstce Hglobal Hdeleg.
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
  assert (Hmief : csr_mie (hart_csr hf) = Z_to_bv 64 32) by congruence.
  assert (Hmstatusf : csr_mstatus (hart_csr hf) = csr_mstatus (hart_csr h)) by congruence.
  assert (Hmidelegf : csr_mideleg (hart_csr hf) = csr_mideleg (hart_csr h)) by congruence.
  assert (Hstcef : sstc_enabled (hart_csr hf) = true) by congruence.
  assert (Hcomparef : csr_stimecmp (hart_csr hf) = compare) by (unfold compare; congruence).
  rewrite Hprivf, scalar_select_only_delegated_sti.
  - assert (Hsamplef : bv_unsigned (clint_mtime (sys_clint sysf)) = (sampled + 1) mod 2 ^ 64).
    { rewrite Hclint. exact (scalar_clint_mtime_after_first_compare (sys_clint sys) compare). }
    now rewrite Hcomparef, Hsamplef.
  - exact Hmief.
  - exact Hstcef.
  - now rewrite Hmstatusf.
  - now rewrite Hmidelegf.
Qed.
