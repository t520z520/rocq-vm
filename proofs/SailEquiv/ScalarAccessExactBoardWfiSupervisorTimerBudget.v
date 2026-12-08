(** * Budgeted WFI with the supervisor timer comparison *)
From Stdlib Require Import List PeanoNat ZArith.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  SailBoardInputs MacroSchedule ScheduledOutcomeUniqueness SeqMacroOutcome ScalarAccessBoardExactPmaBoundary
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessExactBoardWfiIdleSuffix
  ScalarAccessExactBoardWfiWaitingSchedule ScalarAccessExactBoardWfiPendingSchedule
  ScalarAccessExactBoardWfiBudgetEndpoint ScalarAccessExactBoardWfiTimerCompare
  ScalarAccessExactBoardWfiSupervisorTimer.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_wfi_supervisor_timer_budget_endpoint `{FloatOps}
    ram_size fuel sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let first_pending := scalar_ticks_until_compare (sys_clint sys) (csr_stimecmp (hart_csr h)) in
  let count := Nat.min fuel (S first_pending) in
  let wakes := Nat.ltb first_pending fuel in
  let idle := Nat.min fuel first_pending in
  let labels := repeat HWfiIdle idle ++ if wakes then [HWfiWake] else [] in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = true ->
  scalar_pmp_slot16_not_tor_locked s ->
  csr_mie (hart_csr h) = Z_to_bv 64 32 ->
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
  intros board mem first_pending count wakes idle labels Hboundary Hwait Hslot Hmie Hstce.
  destruct (scalar_timer_first_compare (sys_clint sys) (csr_stimecmp (hart_csr h)))
    as [Hquiet Hwake].
  change (bool_decide (bv_unsigned (csr_stimecmp (hart_csr h)) <=
    bv_unsigned (clint_mtime (Nat.iter first_pending clint_tick (sys_clint sys)))) = true) in Hwake.
  apply (scalar_exact_board_wfi_pending_budget_endpoint ram_size fuel first_pending sys h s step_no
     Hboundary Hwait Hslot).
  - intros n Hn. unfold scalar_wfi_sample_pending.
    rewrite pending_interrupts_only_supervisor_timer by assumption.
    now rewrite Hquiet by exact Hn.
  - unfold scalar_wfi_sample_pending.
    rewrite pending_interrupts_only_supervisor_timer by assumption.
    intro Hzero.
    pose proof (f_equal (fun (b : bool) => Z_to_bv 64 (if b then 32 else 0)) Hwake) as Hactive.
    assert (Hbad : Z_to_bv 64 32 = Z_to_bv 64 0) by exact (eq_trans (eq_sym Hactive) Hzero).
    apply (f_equal bv_unsigned) in Hbad. change (32 = 0) in Hbad. discriminate Hbad.
Qed.
