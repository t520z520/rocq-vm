(** * A WFI wake at the last tick can precede a quiet active sample *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  SailBoardInputs MacroSchedule ScheduledOutcomeUniqueness SeqMacroOutcome ScalarAccessBoardExactPmaBoundary
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessExactBoardWfiWaitingSchedule ScalarAccessExactBoardWfiIdleSuffix
  ScalarAccessExactBoardWfiTimerCompare ScalarAccessExactBoardWfiTwoTimers
  ScalarAccessExactBoardWfiTwoTimerSample.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_dual_timer_wfi_wake_then_quiet_at_rollover `{FloatOps}
    ram_size sys h s start :
  let board := sail_rva20s64_board_config ram_size in
  let clock := sys_clint sys in
  let machine := clint_get_mtimecmp clock 0%nat in
  let supervisor := csr_stimecmp (hart_csr h) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = true ->
  scalar_pmp_slot16_not_tor_locked s ->
  hart_priv h = PrivS ->
  csr_mie (hart_csr h) = Z_to_bv 64 160 ->
  sstc_enabled (hart_csr h) = true ->
  bv_bit (csr_mstatus (hart_csr h)) mstatus_SIE_bit = true ->
  bv_bit (csr_mideleg (hart_csr h)) 7 = false ->
  bv_bit (csr_mideleg (hart_csr h)) 5 = true ->
  bv_unsigned (clint_mtime clock) = 2 ^ 64 - 1 ->
  0 < bv_unsigned machine ->
  0 < bv_unsigned supervisor ->
  exists inputs rounds sysf hf sf,
    sail_schedule_outcomes (sail_scalar_physical_effects board) s
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) inputs rounds [HWfiWake] /\
    scalar_exact_board_source_waiting_schedule ram_size sys h inputs [HWfiWake] sysf hf /\
    map input_step_no inputs = [start] /\
    map input_mtime inputs = [clint_mtime clock] /\
    bv_unsigned (clint_mtime (sys_clint sysf)) = 0 /\
    hart_wait hf = false /\
    select_pending_interrupt (hart_csr hf) (hart_priv hf) (derive_irqs board sysf 0)
      (clint_mtime (sys_clint sysf)) = None /\
    R_scalar_exact_board_boundary ram_size sysf hf sf /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros board clock machine supervisor Hboundary Hwait Hslot Hpriv Hmie Hstce Hie Hmdeleg Hsdeleg
    Hlast Hmachine Hsupervisor.
  destruct (scalar_exact_board_wfi_wake_at_first_timer_compare ram_size sys h s start
    Hboundary Hwait Hslot Hmie Hstce)
    as (inputs & rounds & sysf & hf & sf & Hrun & Hsource & Hnumbers & Htimes & _ & Hfinal & Hawake & Hsafe & Hguard).
  pose proof (scalar_exact_board_dual_timer_selection_closed_form ram_size sys h inputs sysf hf
    Hsource Hpriv Hmie Hstce Hie Hmdeleg Hsdeleg) as Hselected.
  change (bv_unsigned (clint_mtime clock) = 2 ^ 64 - 1) in Hlast.
  pose proof (proj2 (bv_unsigned_in_range 64 machine)) as Hmachine_range.
  change (bv_unsigned machine < 2 ^ 64) in Hmachine_range.
  assert (Hmachine_now : bv_unsigned machine <= bv_unsigned (clint_mtime clock)).
  { rewrite Hlast. lia. }
  assert (Hdeadline : Z.min (bv_unsigned machine) (bv_unsigned supervisor) <=
    bv_unsigned (clint_mtime clock)).
  { exact (Z.le_trans _ _ _ (Z.le_min_l _ _) Hmachine_now). }
  assert (Hsample : (Z.max (bv_unsigned (clint_mtime clock))
    (Z.min (bv_unsigned machine) (bv_unsigned supervisor)) + 1) mod 2 ^ 64 = 0).
  { rewrite Z.max_l by exact Hdeadline. rewrite Hlast.
    replace (2 ^ 64 - 1 + 1) with (2 ^ 64) by lia.
    apply Z.mod_same. lia. }
  assert (Hquiet : select_pending_interrupt (hart_csr hf) (hart_priv hf) (derive_irqs board sysf 0)
      (clint_mtime (sys_clint sysf)) = None).
  { change (select_pending_interrupt (hart_csr hf) (hart_priv hf) (derive_irqs board sysf 0)
      (clint_mtime (sys_clint sysf)) =
      if bool_decide (bv_unsigned machine <= (Z.max (bv_unsigned (clint_mtime clock))
        (Z.min (bv_unsigned machine) (bv_unsigned supervisor)) + 1) mod 2 ^ 64)
      then Some IrqMTimer
      else if bool_decide (bv_unsigned supervisor <= (Z.max (bv_unsigned (clint_mtime clock))
        (Z.min (bv_unsigned machine) (bv_unsigned supervisor)) + 1) mod 2 ^ 64)
      then Some IrqSTimer else None) in Hselected.
    rewrite Hsample in Hselected.
    rewrite (bool_decide_false (bv_unsigned machine <= 0)),
      (bool_decide_false (bv_unsigned supervisor <= 0)) in Hselected by lia.
    exact Hselected. }
  assert (Hcount : scalar_clint_ticks_until_mtip clock 0%nat = 0%nat).
  { unfold scalar_clint_ticks_until_mtip, scalar_ticks_until_compare.
    change (Z.to_nat (bv_unsigned machine - bv_unsigned (clint_mtime clock)) = 0%nat).
    destruct (bv_unsigned machine - bv_unsigned (clint_mtime clock)) as [|p|p] eqn:Hdelta;
      [reflexivity| |reflexivity].
    assert (Hpositive : 0 < Z.pos p) by reflexivity.
    lia. }
  change (sail_schedule_outcomes (sail_scalar_physical_effects board) s
    (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) inputs rounds
    (repeat HWfiIdle (Nat.min (scalar_clint_ticks_until_mtip clock 0%nat)
      (scalar_ticks_until_compare clock supervisor)) ++ [HWfiWake])) in Hrun.
  change (scalar_exact_board_source_waiting_schedule ram_size sys h inputs
    (repeat HWfiIdle (Nat.min (scalar_clint_ticks_until_mtip clock 0%nat)
      (scalar_ticks_until_compare clock supervisor)) ++ [HWfiWake]) sysf hf) in Hsource.
  change (map input_step_no inputs = scalar_wfi_idle_step_numbers
    (S (Nat.min (scalar_clint_ticks_until_mtip clock 0%nat)
      (scalar_ticks_until_compare clock supervisor))) start) in Hnumbers.
  change (map input_mtime inputs = scalar_wfi_sampled_times
    (S (Nat.min (scalar_clint_ticks_until_mtip clock 0%nat)
      (scalar_ticks_until_compare clock supervisor))) clock) in Htimes.
  rewrite Hcount in Hrun, Hsource, Hnumbers, Htimes.
  assert (Hlength : length inputs = 1%nat).
  { pose proof (f_equal (@length _) Hnumbers) as Hlength.
    rewrite length_map in Hlength. exact Hlength. }
  destruct (scalar_exact_board_source_waiting_schedule_physical_state
    _ _ _ _ _ _ _ Hsource) as (Hclock & _ & _).
  pose proof (scalar_clint_mtime_after_first_of_two_compares clock machine supervisor) as Htime.
  change (bv_unsigned (clint_mtime (Nat.iter (S (Nat.min
    (scalar_clint_ticks_until_mtip clock 0%nat)
    (scalar_ticks_until_compare clock supervisor))) clint_tick clock)) =
    (Z.max (bv_unsigned (clint_mtime clock))
      (Z.min (bv_unsigned machine) (bv_unsigned supervisor)) + 1) mod 2 ^ 64) in Htime.
  rewrite Hcount in Htime.
  assert (Hzero : bv_unsigned (clint_mtime (sys_clint sysf)) = 0).
  { rewrite Hclock, Hlength. exact (eq_trans Htime Hsample). }
  exists inputs, rounds, sysf, hf, sf.
  split; [exact Hrun|]. split; [exact Hsource|].
  split; [exact Hnumbers|]. split; [exact Htimes|]. split; [exact Hzero|].
  exact (conj Hawake (conj Hquiet (conj Hfinal (conj Hsafe Hguard)))).
Qed.
