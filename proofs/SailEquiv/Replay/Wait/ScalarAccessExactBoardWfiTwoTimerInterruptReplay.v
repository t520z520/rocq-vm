(** * The first active interrupt round after a dual-timer wait *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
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

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_first_timer_wake_then_interrupt `{FloatOps}
    sys h s start irq :
  let board := sail_rva20s64_board_config 0x80000000 in
  let compare := csr_stimecmp (hart_csr h) in
  let count := Nat.min (scalar_clint_ticks_until_mtip (sys_clint sys) 0%nat)
    (scalar_ticks_until_compare (sys_clint sys) compare) in
  let active_sample := Nat.iter (S count) clint_tick (sys_clint sys) in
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
  (if clint_get_mtip active_sample 0%nat then Some IrqMTimer
   else if bool_decide (bv_unsigned compare <= bv_unsigned (clint_mtime active_sample))
        then Some IrqSTimer else None) = Some irq ->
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
  intros board compare count active_sample wake labels step_no outcome Hboundary Hwait Hslot
    Hpriv Hmie Hstce Hie Hmachine_deleg Hsupervisor_deleg Hchoice Hmachine Hsupervisor Hepc Hsd.
  destruct (scalar_exact_board_wfi_wake_at_first_timer_compare
    0x80000000 sys h s start Hboundary Hwait Hslot Hmie Hstce)
    as (inputs & waiting_rounds & sysf & hf & sf & _ & Hsource & Hnumbers & Htimes & _).
  pose proof (scalar_exact_board_dual_timer_priority_after_wfi
    0x80000000 sys h inputs sysf hf Hsource Hpriv Hmie Hstce Hie Hmachine_deleg Hsupervisor_deleg)
    as Hselected.
  assert (Hinterrupt : select_pending_interrupt (hart_csr hf) (hart_priv hf)
    (derive_irqs board sysf 0) (clint_mtime (sys_clint sysf)) = Some irq).
  { exact (eq_trans Hselected Hchoice). }
  pose proof (scalar_exact_board_source_wfi_wake_endpoint _ _ _ _ _ _ _ Hsource count eq_refl)
    as Hhart.
  change (hf = wake) in Hhart.
  subst hf.
  destruct (scalar_exact_board_wake_then_selected_interrupt_replay sys h s count inputs sysf wake
    step_no irq Hsource Hboundary Hslot Hinterrupt Hmachine Hsupervisor Hepc Hsd)
    as (paired_rounds & paired_final & paired_trace & _ & Hlabels & Hrelaxed & _).
  destruct (scalar_exact_board_wake_then_interrupt_has_certified_trace sys h s count inputs sysf wake
    step_no irq Hsource Hboundary Hslot Hinterrupt Hmachine Hsupervisor Hepc Hsd)
    as (rounds & final & trace & Hrun & Hsafe & Hguard & Hfinal).
  assert (Hlength : length inputs = S count).
  { pose proof (f_equal (@length _) Htimes) as Hlength.
    rewrite length_map, scalar_wfi_sampled_times_length in Hlength.
    exact Hlength. }
  exists inputs, sysf, rounds, final, trace.
  split; [exact Hrun|]. split; [exact Hlabels|].
  split; [|exact (conj Hrelaxed (conj Hfinal (conj Hsafe Hguard)))].
  pose proof (scalar_exact_board_source_waiting_schedule_next_clock_sample
    _ _ _ _ _ _ _ step_no false Hsource) as Htime.
  now rewrite Hlength in Htime.
Qed.
