(** * Select the interrupt that stays pending across timer rollover *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  SailBoardInputs MacroSchedule ScheduledOutcomeUniqueness SeqMacroOutcome
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessSourceBoardMacro ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessExactBoardWfiIdleSuffix
  ScalarAccessExactBoardWfiWaitingEndpoint ScalarAccessExactBoardWfiTimerCompare
  ScalarAccessExactBoardWfiTwoTimers ScalarAccessExactBoardWfiTwoTimerPriority
  ScalarAccessExactBoardWfiSelectedInterruptReplay ScalarAccessExactBoardWfiSelectedInterruptSafeReplay
  ScalarAccessExactBoardWfiWaitingSchedule
  ScalarAccessExactBoardWfiNextClockSample DirectRelaxedBoard IrqEquivPriorityDispatch.

From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardWfiTwoTimerSample
  ScalarAccessExactBoardWfiTwoTimerInterruptReplay.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_clint_first_timer_choice_at_rollover clock supervisor :
  let machine := clint_get_mtimecmp clock 0%nat in
  let count := Nat.min (scalar_clint_ticks_until_mtip clock 0%nat)
    (scalar_ticks_until_compare clock supervisor) in
  let active := Nat.iter (S count) clint_tick clock in
  bv_unsigned (clint_mtime clock) = 2 ^ 64 - 1 ->
  (if clint_get_mtip active 0%nat then Some IrqMTimer
   else if bool_decide (bv_unsigned supervisor <= bv_unsigned (clint_mtime active))
        then Some IrqSTimer else None) =
  if bool_decide (bv_unsigned machine = 0) then Some IrqMTimer
  else if bool_decide (bv_unsigned supervisor = 0) then Some IrqSTimer else None.
Proof.
  intros machine count active Hlast.
  destruct (scalar_clint_active_timer_pair_after_first_wake clock 0%nat supervisor)
    as [Hmachine_time Hsupervisor_time].
  set (sample := (Z.max (bv_unsigned (clint_mtime clock))
    (Z.min (bv_unsigned machine) (bv_unsigned supervisor)) + 1) mod 2 ^ 64).
  change (clint_get_mtip active 0%nat = bool_decide (bv_unsigned machine <= sample)) in Hmachine_time.
  change (bool_decide (bv_unsigned supervisor <= bv_unsigned (clint_mtime active)) =
    bool_decide (bv_unsigned supervisor <= sample)) in Hsupervisor_time.
  change (bv_unsigned (clint_mtime clock) = 2 ^ 64 - 1) in Hlast.
  pose proof (bv_unsigned_in_range 64 machine) as Hmachine_range.
  change (0 <= bv_unsigned machine < 2 ^ 64) in Hmachine_range.
  pose proof (proj1 (bv_unsigned_in_range 64 supervisor)) as Hsupervisor_nonnegative.
  change (0 <= bv_unsigned supervisor) in Hsupervisor_nonnegative.
  assert (Hdeadline : Z.min (bv_unsigned machine) (bv_unsigned supervisor)
    <= bv_unsigned (clint_mtime clock)).
  { eapply Z.le_trans; [apply Z.le_min_l|]. rewrite Hlast. lia. }
  assert (Hzero : sample = 0).
  { unfold sample. rewrite Z.max_l by exact Hdeadline. rewrite Hlast.
    replace (2 ^ 64 - 1 + 1) with (2 ^ 64) by lia.
    apply Z.mod_same. lia. }
  rewrite Hmachine_time, Hsupervisor_time, Hzero.
  assert (Hmachine_eq : bool_decide (bv_unsigned machine <= 0) =
    bool_decide (bv_unsigned machine = 0)).
  { destruct (Z.eq_dec (bv_unsigned machine) 0) as [Heq|Hneq].
    - rewrite Heq. reflexivity.
    - rewrite !bool_decide_false by lia. reflexivity. }
  assert (Hsupervisor_eq : bool_decide (bv_unsigned supervisor <= 0) =
    bool_decide (bv_unsigned supervisor = 0)).
  { destruct (Z.eq_dec (bv_unsigned supervisor) 0) as [Heq|Hneq].
    - rewrite Heq. reflexivity.
    - rewrite !bool_decide_false by lia. reflexivity. }
  now rewrite Hmachine_eq, Hsupervisor_eq.
Qed.

Theorem scalar_exact_board_first_timer_wake_then_interrupt_at_rollover `{FloatOps}
    sys h s start irq :
  let board := sail_rva20s64_board_config 0x80000000 in
  let compare := csr_stimecmp (hart_csr h) in
  let count := Nat.min (scalar_clint_ticks_until_mtip (sys_clint sys) 0%nat)
    (scalar_ticks_until_compare (sys_clint sys) compare) in
  let clock := sys_clint sys in
  let machine := clint_get_mtimecmp clock 0%nat in
  let wake := retire_waiting_wfi (Nat.iter count tick_waiting_hart h) in
  let labels := repeat HWfiIdle count ++ [HWfiWake] in
  let step_no := start + Z.of_nat (S count) in
  let outcome := HTrap true (interrupt_code irq) (Z_to_bv 64 0) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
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
   else if bool_decide (bv_unsigned compare = 0) then Some IrqSTimer else None) = Some irq ->
  (sail_target_of_source_irq (hart_csr wake) (hart_priv wake) irq = ST.Machine ->
   (bv_extract 0 2 (csr_mtvec (hart_csr wake)) = Z_to_bv 2 0 \/
    bv_extract 0 2 (csr_mtvec (hart_csr wake)) = Z_to_bv 2 1) /\
   bv_bit (csr_mstatus (hart_csr wake)) 39 = false /\
   bv_bit (csr_mstatus (hart_csr wake)) 38 = false) ->
  (sail_target_of_source_irq (hart_csr wake) (hart_priv wake) irq = ST.Supervisor ->
   bv_extract 0 2 (csr_stvec (hart_csr wake)) = Z_to_bv 2 0 \/
   bv_extract 0 2 (csr_stvec (hart_csr wake)) = Z_to_bv 2 1) ->
  legalize_epc (hart_pc wake) = hart_pc wake ->
  mstatus_sync_sd (csr_mstatus (hart_csr wake)) = csr_mstatus (hart_csr wake) ->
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
  intros board compare count clock machine wake labels step_no outcome
    Hboundary Hwait Hslot Hpriv Hmie Hstce Hie Hmdeleg Hsdeleg Hlast Hchoice
    Hmachine Hsupervisor Hepc Hsd.
  exact (scalar_exact_board_first_timer_wake_then_interrupt sys h s start irq
    Hboundary Hwait Hslot Hpriv Hmie Hstce Hie Hmdeleg Hsdeleg
    (eq_trans (scalar_clint_first_timer_choice_at_rollover clock compare Hlast) Hchoice)
    Hmachine Hsupervisor Hepc Hsd).
Qed.
