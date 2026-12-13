(** * Replay the first selected timer after a reset-reachable wake *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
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
  ScalarAccessExactBoardWfiReachableWakeTrap.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reachable_first_timer_wake_then_interrupt `{FloatOps}
    initial_ram disk sectors sys h s start irq :
  let board := sail_rva20s64_board_config 0x80000000 in
  let compare := csr_stimecmp (hart_csr h) in
  let count := Nat.min (scalar_clint_ticks_until_mtip (sys_clint sys) 0%nat)
    (scalar_ticks_until_compare (sys_clint sys) compare) in
  let active_sample := Nat.iter (S count) clint_tick (sys_clint sys) in
  let wake := retire_waiting_wfi (Nat.iter count tick_waiting_hart h) in
  let labels := repeat HWfiIdle count ++ [HWfiWake] in
  let step_no := start + Z.of_nat (S count) in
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
  (if clint_get_mtip active_sample 0%nat then Some IrqMTimer
   else if bool_decide (bv_unsigned compare <= bv_unsigned (clint_mtime active_sample))
        then Some IrqSTimer else None) = Some irq ->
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
      scalar_wfi_sampled_times (S (S count)) (sys_clint sys) /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sys' /\
    R_scalar_exact_board_boundary 0x80000000 sys' next final /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round))
      (rounds ++ [(false, final, mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf), trace)]) /\
    scalar_pmp_slot16_not_tor_locked final.
Proof.
  intros board compare count active_sample wake labels step_no outcome
    (Hreach & _ & Hboundary) Hwait Hslot Hpriv Hmie Hstce Hie Hmdeleg Hsdeleg Hchoice.
  destruct (scalar_exact_board_wfi_wake_at_first_timer_compare
    0x80000000 sys h s start Hboundary Hwait Hslot Hmie Hstce)
    as (inputs & rounds & sysf & hf & sf & _ & Hwake & _ & _ & Hsteps & Hrelated & _).
  destruct (scalar_exact_board_reachable_wake_interrupt_conditions initial_ram disk sectors
    sys h inputs sysf hf sf count irq Hreach Hsteps Hwake Hrelated)
    as (Hmachine & Hsupervisor & Hepc & Hsd).
  exact (scalar_exact_board_first_timer_wake_then_interrupt sys h s start irq
    Hboundary Hwait Hslot Hpriv Hmie Hstce Hie Hmdeleg Hsdeleg Hchoice
    Hmachine Hsupervisor Hepc Hsd).
Qed.
