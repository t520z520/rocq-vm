(** * A waiting machine Hart wakes at its timer compare and then traps *)
From Stdlib Require Import List ZArith NArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus SailScalarPhysicalBus SailBoardInputs
  MacroSchedule ScheduledOutcomeUniqueness SeqMacroOutcome ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessSourceBoardMacro ScalarAccessPmpSlot16
  ScalarAccessExactBoardWfiIdleSuffix ScalarAccessExactBoardWfiWaitingEndpoint
  ScalarAccessExactBoardWfiTimerCompare ScalarAccessExactBoardWfiTimerInterruptReplay
  ScalarAccessExactBoardWfiSelectedInterruptReplay
  ScalarAccessExactBoardWfiWaitingSchedule ScalarAccessExactBoardWfiNextClockSample
  DirectRelaxedBoard ScalarAccessBoardExactPmaSourceLabelledRelaxed.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_wfi_timer_trap_registers h count :
  let wake := retire_waiting_wfi (Nat.iter count tick_waiting_hart h) in
  csr_mtvec (hart_csr wake) = csr_mtvec (hart_csr h) /\
  csr_mstatus (hart_csr wake) = csr_mstatus (hart_csr h).
Proof.
  induction count as [|count IH]; [split; reflexivity|exact IH].
Qed.

Theorem scalar_exact_board_wake_at_compare_then_timer_interrupt `{FloatOps}
    sys h s start :
  let board := sail_rva20s64_board_config 0x80000000 in
  let compare := clint_get_mtimecmp (sys_clint sys) 0%nat in
  let count := scalar_clint_ticks_until_mtip (sys_clint sys) 0%nat in
  let sampled := Z.max (bv_unsigned (clint_mtime (sys_clint sys))) (bv_unsigned compare) in
  let labels := repeat HWfiIdle count ++ [HWfiWake] in
  let step_no := start + Z.of_nat (S count) in
  let outcome := HTrap true (interrupt_code IrqMTimer) (Z_to_bv 64 0) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = true ->
  scalar_pmp_slot16_not_tor_locked s ->
  hart_priv h = PrivM ->
  csr_mie (hart_csr h) = Z_to_bv 64 128 ->
  bv_bit (csr_mstatus (hart_csr h)) mstatus_MIE_bit = true ->
  bv_bit (csr_mideleg (hart_csr h)) 7 = false ->
  (sampled + 1 < 2 ^ 64 \/ bv_unsigned compare = 0) ->
  (bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 0 \/
   bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 1) ->
  bv_bit (csr_mstatus (hart_csr h)) 39 = false ->
  bv_bit (csr_mstatus (hart_csr h)) 38 = false ->
  legalize_epc (bv_add_Z (hart_pc h) 4) = bv_add_Z (hart_pc h) 4 ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  exists inputs sysf hf rounds final trace,
    let next := apply_trap hf true (interrupt_code IrqMTimer) (Z_to_bv 64 0) in
    let sys' := scalar_source_board_tick (scalar_source_board next sysf (sys_ram sysf)) in
    sail_schedule_outcomes (sail_scalar_physical_effects board) s
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
      (inputs ++ [sail_board_macro_input 0x80000000 sysf step_no false])
      (rounds ++ [(false, final, mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf), trace)])
      (labels ++ [outcome]) /\
    scalar_exact_board_source_labelled_schedule sys h
      (map (fun label => (mkHartMacroObservation label [], [])) (labels ++ [outcome])) sys' next /\
    map input_step_no (inputs ++ [sail_board_macro_input 0x80000000 sysf step_no false]) =
      scalar_wfi_idle_step_numbers (S (S count)) start /\
    map input_mtime (inputs ++ [sail_board_macro_input 0x80000000 sysf step_no false]) =
      scalar_wfi_sampled_times (S (S count)) (sys_clint sys) /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sys' /\
    R_scalar_exact_board_boundary 0x80000000 sys' next final.
Proof.
  intros board compare count sampled labels step_no outcome Hboundary Hwait Hslot
    Hpriv Hmie Hglobal Hdeleg Hrange Hvec H39 H38 Hepc Hsd.
  destruct (scalar_exact_board_wfi_wake_at_compare 0x80000000 sys h s start
    Hboundary Hwait Hslot Hmie)
    as (inputs & waiting_rounds & sysf & hf & sf & _ & Hsource & Hnumbers & Htimes & _).
  pose proof (scalar_wfi_timer_still_pending_after_compare
    (clint_mtime (sys_clint sys)) compare Hrange) as Htimer.
  pose proof (scalar_exact_board_source_wfi_wake_endpoint _ _ _ _ _ _ _
    Hsource count eq_refl) as Hhart.
  destruct (scalar_wfi_timer_trap_registers h count) as (Hvecf & Hstatusf).
  rewrite <- Hhart in Hvecf, Hstatusf.
  pose proof (scalar_exact_board_source_wfi_wake_pc _ _ _ _ _ _ _ count Hsource eq_refl) as Hpc.
  destruct (scalar_exact_board_timer_interrupt_replay_after_wfi sys h s start inputs sysf hf
    Hsource Hnumbers Hboundary Hslot Hpriv Hmie Hglobal Hdeleg Htimer
    ltac:(now rewrite Hvecf) ltac:(now rewrite Hstatusf) ltac:(now rewrite Hstatusf)
    ltac:(now rewrite Hpc) ltac:(now rewrite Hstatusf))
    as (rounds & final & trace & Hrun & Hlabels & Hsteps & Hfinal).
  assert (Hlength : length inputs = S count).
  { pose proof (f_equal (@length _) Htimes) as Hlength.
    rewrite map_length, scalar_wfi_sampled_times_length in Hlength.
    exact Hlength. }
  exists inputs, sysf, hf, rounds, final, trace.
  split; [exact Hrun|]. split; [exact Hlabels|]. split; [exact Hsteps|].
  split.
  - pose proof (scalar_exact_board_source_waiting_schedule_next_clock_sample
      _ _ _ _ _ _ _ step_no false Hsource) as Htime.
    now rewrite Hlength in Htime.
  - split; [|exact Hfinal].
    exact (scalar_exact_board_source_labelled_schedule_in_relaxed_board _ _ _ _ _ Hlabels).
Qed.
