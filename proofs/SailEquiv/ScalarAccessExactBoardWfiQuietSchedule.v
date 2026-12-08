(** * Exact finite WFI waiting during a quiet interrupt sampling interval *)
From Stdlib Require Import List PeanoNat ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  SailBoardInputs MacroSchedule ScheduledOutcomeUniqueness SeqMacroOutcome
  ScalarAccessBoardWaiting ScalarAccessBoardExactPmaBoundary ScalarAccessSourceBoardMacro
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessExactBoardWfiIdleSuffix
  ScalarAccessExactBoardWfiWaitingSchedule ScalarAccessExactBoardWfiPendingSchedule.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_exact_board_source_waiting_schedule_quiet `{FloatOps}
    ram_size sys h inputs labels sysf hf :
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs labels sysf hf ->
  hart_wait h = true ->
  (forall n, (n < length inputs)%nat ->
    scalar_wfi_sample_pending (hart_csr h) (sys_sig sys) (sys_clint sys) n = Z_to_bv 64 0) ->
  labels = repeat HWfiIdle (length inputs) /\
  hf = Nat.iter (length inputs) tick_waiting_hart h /\ hart_wait hf = true.
Proof.
  induction 1 as [sys h | sys h step_no outcome next h' inputs labels sysf hf
    Hwaiting Hmacro Hendpoint Hsource Htail IH]; intros Hwait Hquiet.
  - exact (conj eq_refl (conj eq_refl Hwait)).
  - set (board := sail_rva20s64_board_config ram_size).
    set (irqs := derive_irqs board sys 0).
    set (mtime := clint_mtime (sys_clint sys)).
    assert (Hnow : pending_interrupts (hart_csr h) irqs mtime = Z_to_bv 64 0).
    { exact (Hquiet O (Nat.lt_0_succ (length inputs))). }
    assert (Hexit : irq_exit_wfi irqs = false) by reflexivity.
    destruct (scalar_waiting_source_unique
      (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      (board_to_platform_cfg board 0) irqs mtime h (sys_ram sys) _ _ _ Hwait Hexit Hmacro)
      as (Houtcome & Hhart & _).
    injection Houtcome as Houtcome.
    unfold waiting_wfi_outcome in Houtcome.
    unfold step_waiting_wfi in Hhart.
    rewrite Hnow, Hexit in Houtcome, Hhart.
    change (outcome = HWfiIdle) in Houtcome.
    change (h' = tick_waiting_hart h) in Hhart.
    subst h' next.
    assert (Hquiet_tail : forall n, (n < length inputs)%nat ->
      scalar_wfi_sample_pending (hart_csr (tick_waiting_hart h))
        (sys_sig (scalar_source_board_tick (scalar_source_board (tick_waiting_hart h) sys (sys_ram sys))))
        (sys_clint (scalar_source_board_tick (scalar_source_board (tick_waiting_hart h) sys (sys_ram sys)))) n =
        Z_to_bv 64 0).
    { intros n Hn.
      exact (eq_trans (scalar_wfi_sample_pending_after_idle h sys n)
        (Hquiet (S n) (proj1 (Nat.succ_lt_mono n (length inputs)) Hn))). }
    destruct (IH Hwait Hquiet_tail) as (Hlabels & Hfinal & Hfinal_wait).
    split; [now rewrite Houtcome, Hlabels|].
    split; [|exact Hfinal_wait].
    change (hf = Nat.iter (S (length inputs)) tick_waiting_hart h).
    rewrite Nat.iter_succ_r. exact Hfinal.
Qed.

Theorem scalar_exact_board_wfi_quiet_replay `{FloatOps}
    ram_size fuel sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = true ->
  scalar_pmp_slot16_not_tor_locked s ->
  (forall n, (n < fuel)%nat ->
    scalar_wfi_sample_pending (hart_csr h) (sys_sig sys) (sys_clint sys) n = Z_to_bv 64 0) ->
  exists inputs rounds sysf hf sf,
    sail_schedule_outcomes (sail_scalar_physical_effects board) s mem
      inputs rounds (repeat HWfiIdle fuel) /\
    scalar_exact_board_source_waiting_schedule ram_size sys h inputs (repeat HWfiIdle fuel) sysf hf /\
    map input_step_no inputs = scalar_wfi_idle_step_numbers fuel step_no /\
    map input_mtime inputs = scalar_wfi_sampled_times fuel (sys_clint sys) /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sysf /\
    R_scalar_exact_board_boundary ram_size sysf hf sf /\
    hf = Nat.iter fuel tick_waiting_hart h /\ hart_wait hf = true /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros board mem Hboundary Hwait Hslot Hquiet.
  destruct (scalar_exact_board_wfi_waiting_schedule_preserves_slot16
    ram_size fuel sys h s step_no Hboundary Hwait Hslot)
    as (inputs & rounds & labels & sysf & hf & sf & Hsail & Hsource & Hsteps
      & Hfinal & Htraces & Hfinal_slot & Hnumbers & Hfuel & Hstop & Hshape).
  assert (Hquiet_inputs : forall n, (n < length inputs)%nat ->
    scalar_wfi_sample_pending (hart_csr h) (sys_sig sys) (sys_clint sys) n = Z_to_bv 64 0).
  { intros n Hn. apply Hquiet. clear - Hn Hfuel. lia. }
  destruct (scalar_exact_board_source_waiting_schedule_quiet
    ram_size sys h inputs labels sysf hf Hsource Hwait Hquiet_inputs)
    as (Hlabels & Hfinal_hart & Hfinal_wait).
  destruct Hstop as [Hlength | Hwoke]; [|congruence].
  pose proof (scalar_exact_board_source_waiting_schedule_sampled_times
    ram_size sys h inputs labels sysf hf Hsource) as Htimes.
  rewrite Hlabels, Hlength in Hsail, Hsource.
  rewrite Hlength in Hnumbers, Htimes, Hfinal_hart.
  exists inputs, rounds, sysf, hf, sf.
  exact (conj Hsail (conj Hsource (conj Hnumbers (conj Htimes (conj Hsteps
    (conj Hfinal (conj Hfinal_hart (conj Hfinal_wait (conj Htraces Hfinal_slot))))))))).
Qed.
