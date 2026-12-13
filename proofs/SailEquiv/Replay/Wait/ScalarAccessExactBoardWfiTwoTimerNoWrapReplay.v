(** * Select the generated interrupt round from the nonwrapping timer sample *)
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

Lemma scalar_clint_first_timer_choice_without_wrap clock supervisor :
  let machine := clint_get_mtimecmp clock 0%nat in
  let count := Nat.min (scalar_clint_ticks_until_mtip clock 0%nat)
    (scalar_ticks_until_compare clock supervisor) in
  let active := Nat.iter (S count) clint_tick clock in
  let sample := Z.max (bv_unsigned (clint_mtime clock))
    (Z.min (bv_unsigned machine) (bv_unsigned supervisor)) + 1 in
  sample < 2 ^ 64 ->
  (if clint_get_mtip active 0%nat then Some IrqMTimer
   else if bool_decide (bv_unsigned supervisor <= bv_unsigned (clint_mtime active))
        then Some IrqSTimer else None) =
  Some (if bool_decide (bv_unsigned machine <= sample) then IrqMTimer else IrqSTimer).
Proof.
  intros machine count active sample Hnowrap.
  destruct (scalar_clint_active_timer_pair_after_first_wake clock 0%nat supervisor)
    as [Hmachine_time Hsupervisor_time].
  change (clint_get_mtip active 0%nat =
    bool_decide (bv_unsigned machine <= sample mod 2 ^ 64)) in Hmachine_time.
  change (bool_decide (bv_unsigned supervisor <= bv_unsigned (clint_mtime active)) =
    bool_decide (bv_unsigned supervisor <= sample mod 2 ^ 64)) in Hsupervisor_time.
  assert (Hnonnegative : 0 <= sample).
  { unfold sample.
    pose proof (proj1 (bv_unsigned_in_range 64 (clint_mtime clock))).
    pose proof (Z.le_max_l (bv_unsigned (clint_mtime clock))
      (Z.min (bv_unsigned machine) (bv_unsigned supervisor))). lia. }
  rewrite (Z.mod_small sample (2 ^ 64)) in Hmachine_time, Hsupervisor_time by lia.
  rewrite Hmachine_time, Hsupervisor_time.
  destruct (bool_decide (bv_unsigned machine <= sample)) eqn:Hmachine; [reflexivity|].
  apply bool_decide_eq_false in Hmachine.
  assert (Hdeadline : Z.min (bv_unsigned machine) (bv_unsigned supervisor) <= sample).
  { unfold sample.
    pose proof (Z.le_max_r (bv_unsigned (clint_mtime clock))
      (Z.min (bv_unsigned machine) (bv_unsigned supervisor))). lia. }
  assert (Hsupervisor : bv_unsigned supervisor <= sample).
  { destruct (Z_le_gt_dec (bv_unsigned machine) (bv_unsigned supervisor)) as [Horder|Horder].
    - rewrite Z.min_l in Hdeadline by exact Horder. contradiction.
    - rewrite Z.min_r in Hdeadline by lia. exact Hdeadline. }
  now rewrite (bool_decide_true _ Hsupervisor).
Qed.

Theorem scalar_exact_board_first_timer_wake_then_interrupt_without_wrap `{FloatOps}
    sys h s start :
  let board := sail_rva20s64_board_config 0x80000000 in
  let compare := csr_stimecmp (hart_csr h) in
  let count := Nat.min (scalar_clint_ticks_until_mtip (sys_clint sys) 0%nat)
    (scalar_ticks_until_compare (sys_clint sys) compare) in
  let clock := sys_clint sys in
  let machine := clint_get_mtimecmp clock 0%nat in
  let sample := Z.max (bv_unsigned (clint_mtime clock))
    (Z.min (bv_unsigned machine) (bv_unsigned compare)) + 1 in
  let irq := if bool_decide (bv_unsigned machine <= sample) then IrqMTimer else IrqSTimer in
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
  sample < 2 ^ 64 ->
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
  intros board compare count clock machine sample irq wake labels step_no outcome
    Hboundary Hwait Hslot Hpriv Hmie Hstce Hie Hmdeleg Hsdeleg Hnowrap Hmachine Hsupervisor Hepc Hsd.
  exact (scalar_exact_board_first_timer_wake_then_interrupt sys h s start irq
    Hboundary Hwait Hslot Hpriv Hmie Hstce Hie Hmdeleg Hsdeleg
    (scalar_clint_first_timer_choice_without_wrap clock compare Hnowrap)
    Hmachine Hsupervisor Hepc Hsd).
Qed.
