(** * Replay the two rounds across a reset-reachable timer rollover *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  SailBoardInputs MacroSchedule ScheduledOutcomeUniqueness SeqMacroOutcome DirectRelaxedBoard
  ScalarAccessSourceBoardMacro ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessExactBoardWfiWaitingSchedule ScalarAccessExactBoardWfiTimerCompare
  ScalarAccessExactBoardWfiTwoTimers ScalarAccessExactBoardWfiTwoTimerInterruptReplay
  ScalarAccessExactBoardWfiReachableTimerReplay ScalarAccessExactBoardWfiTwoTimerRolloverInterrupt.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reachable_first_timer_wake_then_interrupt_at_rollover `{FloatOps}
    initial_ram disk sectors sys h s start irq :
  let board := sail_rva20s64_board_config 0x80000000 in
  let compare := csr_stimecmp (hart_csr h) in
  let clock := sys_clint sys in
  let machine := clint_get_mtimecmp clock 0%nat in
  let wake := retire_waiting_wfi h in
  let labels := [HWfiWake] in
  let step_no := start + 1 in
  let outcome := HTrap true (interrupt_code irq) (Z_to_bv 64 0) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = true ->
  scalar_pmp_slot16_not_tor_locked s ->
  hart_priv h = PrivS ->
  csr_mie (hart_csr h) = Z_to_bv 64 160 ->
  sstc_enabled (hart_csr h) = true ->
  bv_bit (csr_mstatus (hart_csr h)) mstatus_SIE_bit = true ->
  bv_bit (csr_mideleg (hart_csr h)) 7 = false ->
  bv_bit (csr_mideleg (hart_csr h)) 5 = true ->
  bv_unsigned (clint_mtime clock) = 2 ^ 64 - 1 ->
  (if bool_decide (bv_unsigned machine = 0) then Some IrqMTimer
   else if bool_decide (bv_unsigned compare = 0) then Some IrqSTimer else None)
    = Some irq ->
  exists inputs sysf rounds final trace,
    let next := apply_trap wake true (interrupt_code irq) (Z_to_bv 64 0) in
    let sys' := scalar_source_board_tick (scalar_source_board next sysf (sys_ram sysf)) in
    sail_schedule_outcomes (sail_scalar_physical_effects board) s
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
      (inputs ++ [sail_board_macro_input 0x80000000 sysf step_no false])
      (rounds ++ [(false, final, mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf), trace)])
      (labels ++ [outcome]) /\
    scalar_exact_board_source_labelled_schedule sys h
      (map (fun label => (mkHartMacroObservation label [], [])) (labels ++ [outcome])) sys' next /\
    map input_mtime (inputs ++ [sail_board_macro_input 0x80000000 sysf step_no false]) =
      [clint_mtime clock; Z_to_bv 64 0] /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sys' /\
    R_scalar_exact_board_boundary 0x80000000 sys' next final /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round))
      (rounds ++ [(false, final, mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf), trace)]) /\
    scalar_pmp_slot16_not_tor_locked final.
Proof.
  intros board compare clock machine wake labels step_no outcome
    Hinvariant Hwait Hslot Hpriv Hmie Hstce Hie Hmdeleg Hsdeleg Hlast Hchoice.
  pose proof (proj2 (bv_unsigned_in_range 64 machine)) as Hmachine_range.
  change (bv_unsigned machine < 2 ^ 64) in Hmachine_range.
  assert (Hcount : scalar_clint_ticks_until_mtip clock 0%nat = 0%nat).
  { unfold scalar_clint_ticks_until_mtip, scalar_ticks_until_compare.
    change (Z.to_nat (bv_unsigned machine - bv_unsigned (clint_mtime clock)) = 0%nat).
    destruct (bv_unsigned machine - bv_unsigned (clint_mtime clock)) as [|p|p] eqn:Hdelta;
      [reflexivity| |reflexivity].
    assert (0 < Z.pos p) by reflexivity. lia. }
  destruct (scalar_exact_board_reachable_first_timer_wake_then_interrupt
    initial_ram disk sectors sys h s start irq Hinvariant Hwait Hslot Hpriv Hmie Hstce
    Hie Hmdeleg Hsdeleg
    (eq_trans (scalar_clint_first_timer_choice_at_rollover clock compare Hlast) Hchoice))
    as (inputs & sysf & rounds & final & trace & Hrun & Hsource & Hsamples
        & Hsteps & Hrelated & Hsafe & Hslot_final).
  cbv zeta in Hrun, Hsource, Hsamples, Hsteps, Hrelated.
  fold compare clock in Hrun, Hsource, Hsamples, Hsteps, Hrelated.
  rewrite Hcount in Hrun, Hsource, Hsamples, Hsteps, Hrelated.
  assert (Hstep_no : start + Z.of_nat (S (Nat.min 0 (scalar_ticks_until_compare clock compare))) =
    step_no) by reflexivity.
  rewrite Hstep_no in Hrun, Hsamples.
  assert (Hzero : clint_mtime (clint_tick clock) = Z_to_bv 64 0).
  { apply bv_eq.
    change (bv_unsigned (bv_add_Z (clint_mtime clock) 1) = bv_unsigned (Z_to_bv 64 0)).
    rewrite bv_add_Z_unsigned, Hlast. vm_compute. reflexivity. }
  change (map input_mtime (inputs ++ [sail_board_macro_input 0x80000000 sysf step_no false]) =
    [clint_mtime clock; clint_mtime (clint_tick clock)]) in Hsamples.
  rewrite Hzero in Hsamples.
  exists inputs, sysf, rounds, final, trace.
  exact (conj Hrun (conj Hsource (conj Hsamples
    (conj Hsteps (conj Hrelated (conj Hsafe Hslot_final)))))).
Qed.
