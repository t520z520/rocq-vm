(** * Budgeted WFI with machine and supervisor timer comparisons *)
From Stdlib Require Import List PeanoNat ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  SailBoardInputs MacroSchedule ScheduledOutcomeUniqueness SeqMacroOutcome ScalarAccessBoardExactPmaBoundary
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessExactBoardWfiIdleSuffix
  ScalarAccessExactBoardWfiWaitingSchedule ScalarAccessExactBoardWfiPendingSchedule
  ScalarAccessExactBoardWfiBudgetEndpoint ScalarAccessExactBoardWfiTimerCompare
  ScalarAccessExactBoardWfiTwoTimerPending.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_wfi_two_timer_budget_endpoint `{FloatOps}
    ram_size fuel sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let machine := scalar_clint_ticks_until_mtip (sys_clint sys) 0%nat in
  let supervisor := scalar_ticks_until_compare (sys_clint sys) (csr_stimecmp (hart_csr h)) in
  let first_pending := Nat.min machine supervisor in
  let count := Nat.min fuel (S first_pending) in
  let wakes := Nat.ltb first_pending fuel in
  let idle := Nat.min fuel first_pending in
  let labels := repeat HWfiIdle idle ++ if wakes then [HWfiWake] else [] in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = true ->
  scalar_pmp_slot16_not_tor_locked s ->
  csr_mie (hart_csr h) = Z_to_bv 64 160 ->
  sstc_enabled (hart_csr h) = true ->
  exists inputs rounds sysf hf sf,
    sail_schedule_outcomes (sail_scalar_physical_effects board) s mem inputs rounds labels /\
    scalar_exact_board_source_waiting_schedule ram_size sys h inputs labels sysf hf /\
    map input_step_no inputs = scalar_wfi_idle_step_numbers count step_no /\
    map input_mtime inputs = scalar_wfi_sampled_times count (sys_clint sys) /\
    R_scalar_exact_board_boundary ram_size sysf hf sf /\
    hf = (if wakes then retire_waiting_wfi else fun waiting => waiting)
      (Nat.iter idle tick_waiting_hart h) /\
    hart_wait hf = Nat.leb fuel first_pending /\
    sys_clint sysf = Nat.iter count clint_tick (sys_clint sys) /\
    sys_rom sysf = sys_rom sys /\ sys_ram sysf = sys_ram sys /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros board mem machine supervisor first_pending count wakes idle labels Hboundary Hwait Hslot
    Hmie Hstce.
  destruct (scalar_wfi_first_enabled_timer_pending sys h Hmie Hstce) as (Hquiet & Hpending).
  exact (scalar_exact_board_wfi_pending_budget_endpoint ram_size fuel first_pending sys h s step_no
     Hboundary Hwait Hslot Hquiet Hpending).
Qed.
